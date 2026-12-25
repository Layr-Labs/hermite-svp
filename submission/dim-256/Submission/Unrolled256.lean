import Submission.Input

namespace HermiteSVP.Unrolled256

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 8192


private theorem length_flatMap_const {α : Type} (k : Nat) (f : Nat → List α)
    (hflen : ∀ j, (f j).length = k) :
    ∀ N : Nat, ((List.range N).flatMap f).length = k * N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hflen N]
    ring

private theorem getElem?_flatMap_const {α : Type} (k : Nat) (f : Nat → List α)
    (hflen : ∀ j, (f j).length = k) :
    ∀ (N i r : Nat), i < N → r < k →
      ((List.range N).flatMap f)[k * i + r]? = (f i)[r]? := by
  intro N
  induction N with
  | zero => intro _ _ hi; omega
  | succ N ih =>
    intro i r hi hr
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range N).flatMap f).length = k * N := length_flatMap_const k f hflen N
    by_cases hlt : i < N
    · have hki : k * i + r < k * N := by
        have h1 : k * (i + 1) ≤ k * N := Nat.mul_le_mul_left k (by omega)
        rw [Nat.mul_succ] at h1; omega
      rw [List.getElem?_append_left (by omega)]
      exact ih i r hlt hr
    · have heq : i = N := by omega
      rw [heq, List.getElem?_append_right (by omega), show k * N + r - ((List.range N).flatMap f).length = r by omega]

private abbrev word := BitVec.ofNat 64

private theorem word_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    word a ≠ word b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact hne h1

private theorem setReg_getReg_ne (s : State) (rd : Reg) (v : Word) (r : Reg) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> cases r <;> simp_all

private theorem setReg_getReg_eq (s : State) (rd : Reg) (v : Word) (hne : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> simp_all

private theorem setPC_getReg (s : State) (p : Word) (r : Reg) : (s.setPC p).getReg r = s.getReg r := rfl
private theorem setMem_getReg (s : State) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := rfl

private theorem pc_step (idx : Nat) :
    word (4096 + 4 * idx) + 4#64 = word (4096 + 4 * (idx + 1)) := by
  change BitVec.ofNat 64 (4096 + 4 * idx) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (4096 + 4 * (idx + 1))
  rw [← BitVec.ofNat_add, show 4096 + 4 * idx + 4 = 4096 + 4 * (idx + 1) by omega]

private theorem getReg_exec_SLLI (s : State) (rd rs : Reg) (sh : BitVec 6) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]
private theorem getMem_exec_SLLI (s : State) (rd rs : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr s (.SLLI rd rs sh)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_LD (s : State) (rd rs : Reg) (imm : BitVec 12) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.LD rd rs imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]
private theorem getMem_exec_LD (s : State) (rd rs : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.LD rd rs imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_SRAI (s : State) (rd rs : Reg) (sh : BitVec 6) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.SRAI rd rs sh)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]
private theorem getMem_exec_SRAI (s : State) (rd rs : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr s (.SRAI rd rs sh)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_SD (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 imm)).getReg r = s.getReg r := by
  rfl
private theorem getMem_exec_SD (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a =
      if a = s.getReg rs1 + signExtend12 imm then s.getReg rs2 else s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setMem]
  by_cases h : a = s.getReg rs1 + signExtend12 imm
  · subst h; simp
  · simp [h]

private theorem getReg_exec_ADD (s : State) (rd rs1 rs2 : Reg) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]
private theorem getMem_exec_ADD (s : State) (rd rs1 rs2 : Reg) (a : Word) :
    (execInstrBr s (.ADD rd rs1 rs2)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_ADDI (s : State) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]
private theorem getMem_exec_ADDI (s : State) (rd rs1 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.ADDI rd rs1 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_BEQ (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]
  by_cases h : (s.getReg rs1 == s.getReg rs2) = true
  · simp [h, setPC_getReg]
  · simp [h, setPC_getReg]
private theorem getMem_exec_BEQ (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]
  by_cases h : (s.getReg rs1 == s.getReg rs2) = true
  · simp [h, MachineState.setPC, MachineState.getMem]
  · simp [h, MachineState.setPC, MachineState.getMem]
private theorem pc_exec_BEQ_true (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (h : s.getReg rs1 = s.getReg rs2) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).pc = s.pc + signExtend13 imm := by
  dsimp only [execInstrBr]; simp [h, MachineState.setPC]
private theorem pc_exec_BEQ_false (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (h : (s.getReg rs1 == s.getReg rs2) = false) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).pc = s.pc + 4#64 := by
  dsimp only [execInstrBr]; simp [h, MachineState.setPC]

private theorem getReg_exec_JAL (s : State) (rd : Reg) (imm : BitVec 21) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]
private theorem getMem_exec_JAL (s : State) (rd : Reg) (imm : BitVec 21) (a : Word) :
    (execInstrBr s (.JAL rd imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl
private theorem pc_exec_JAL (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).pc = s.pc + signExtend21 imm := by
  dsimp only [execInstrBr]; rfl

private theorem word_shl3 (k : Nat) (_hkle : k ≤ 1024) :
    (word k) <<< (3 : Nat) = word (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

private theorem word_shl1 (k : Nat) (_hkle : k ≤ 1024) :
    (word (8 * k)) <<< (1 : Nat) = word (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem signExtend12_ofNat_small (off : Nat) (hoff : off < 2048) :
    signExtend12 (BitVec.ofNat 12 off) = word off := by
  apply BitVec.eq_of_toInt_eq
  have h1 : (signExtend12 (BitVec.ofNat 12 off)).toInt = (BitVec.ofNat 12 off).toInt := by
    unfold signExtend12; exact BitVec.toInt_signExtend_of_le (by decide)
  rw [h1]
  have h2 : (BitVec.ofNat 12 off).toInt = (off : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have h3 : (word off).toInt = (off : Int) := by
    rw [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [h2, h3]

private theorem accessValid_of_bounds (addr : Nat) (halign : addr % 8 = 0) (hhi : addr + 8 ≤ MEMORY_BYTES) :
    accessValid (word addr) 8 = true := by
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt : addr < 2 ^ 64 := by omega
  unfold accessValid rangeValid word
  have hmod : addr % 2 ^ 64 = addr := Nat.mod_eq_of_lt hlt
  simp only [BitVec.toNat_ofNat, hmod, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨hhi, halign⟩


private theorem decodeSigned_three_sext (x : BitVec 64) :
    (x.toNat : Int) + (2 : Int) ^ 64 * (((BitVec.sshiftRight x 63).toNat : Int) + (2 : Int) ^ 64 * (BitVec.sshiftRight x 63).toInt) = x.toInt := by
  by_cases h : x.toNat < 2 ^ 63
  · have hmsb : x.msb = false := by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
    have hbit63 : x[63] = false := by
      have := BitVec.msb_eq_getLsbD_last (x := x); simpa [hmsb] using this
    have hsr : BitVec.sshiftRight x 63 = 0#64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_sshiftRight, BitVec.getElem_zero]
      split
      · have hi0 : i = 0 := by omega
        subst hi0; exact hbit63
      · exact hmsb
    have hti : x.toInt = (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
    rw [hsr, hti]; simp
  · have hmsb : x.msb = true := by
      rw [BitVec.msb_eq_decide, decide_eq_true_iff]; omega
    have hbit63 : x[63] = true := by
      have := BitVec.msb_eq_getLsbD_last (x := x); simpa [hmsb] using this
    have hsr : BitVec.sshiftRight x 63 = BitVec.allOnes 64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
      split
      · have hi0 : i = 0 := by omega
        subst hi0; exact hbit63
      · exact hmsb
    have hti : x.toInt = (x.toNat : Int) - (2 : Int) ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; norm_cast
    have hneg1 : (BitVec.allOnes 64).toInt = -1 := by decide
    have hnat1 : ((BitVec.allOnes 64).toNat : Int) = (2 : Int) ^ 64 - 1 := by decide
    rw [hsr, hneg1, hnat1, hti]; ring

/-- Sign-extending the top limb of a two-limb encoding into a third limb preserves the value. -/
private theorem decodeSigned_three_two (lo hi : BitVec 64) :
    (lo.toNat : Int) + (2 : Int) ^ 64 * ((hi.toNat : Int) + (2 : Int) ^ 64 * (BitVec.sshiftRight hi 63).toInt) =
      (lo.toNat : Int) + (2 : Int) ^ 64 * hi.toInt := by
  have h := decodeSigned_three_sext hi
  by_cases hh : hi.toNat < 2 ^ 63
  · have hti : hi.toInt = (hi.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
    have hsr : BitVec.sshiftRight hi 63 = 0#64 := by
      have hmsb : hi.msb = false := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
      have hbit63 : hi[63] = false := by
        have := BitVec.msb_eq_getLsbD_last (x := hi); simpa [hmsb] using this
      apply BitVec.eq_of_getElem_eq; intro i hi'
      simp only [BitVec.getElem_sshiftRight, BitVec.getElem_zero]
      split
      · have hi0 : i = 0 := by omega
        subst hi0; exact hbit63
      · exact hmsb
    rw [hsr, hti]; simp
  · have hti : hi.toInt = (hi.toNat : Int) - (2 : Int) ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; norm_cast
    have hsr : BitVec.sshiftRight hi 63 = BitVec.allOnes 64 := by
      have hmsb : hi.msb = true := by rw [BitVec.msb_eq_decide, decide_eq_true_iff]; omega
      have hbit63 : hi[63] = true := by
        have := BitVec.msb_eq_getLsbD_last (x := hi); simpa [hmsb] using this
      apply BitVec.eq_of_getElem_eq; intro i hi'
      simp only [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
      split
      · have hi0 : i = 0 := by omega
        subst hi0; exact hbit63
      · exact hmsb
    have hneg1 : (BitVec.allOnes 64).toInt = -1 := by decide
    rw [hsr, hneg1, hti]; ring

private def encSd (rs2 : Nat) (off : Nat) : BitVec 32 :=
  let imm := off &&& 0xFFF
  let hi := (imm >>> 5) &&& 0x7F
  let lo := imm &&& 0x1F
  BitVec.ofNat 32 ((hi <<< 25) ||| (rs2 <<< 20) ||| (11 <<< 15) ||| (3 <<< 12) ||| (lo <<< 7) ||| 0x23)

private def preCode : List (BitVec 32) := [0x00361393, 0x00100293, 0xfff68e13, 0x000e0463, 0x0150106f]
private def step1Code (i : Nat) : List (BitVec 32) :=
  [0x00853303, 0x43f35413, encSd 6 (24 * i), encSd 8 (24 * i + 8), encSd 8 (24 * i + 16), 0x00750533]
private def step2Code (i : Nat) : List (BitVec 32) :=
  [0x00853303, 0x01053403, 0x43f45493, encSd 6 (24 * i), encSd 8 (24 * i + 8), encSd 9 (24 * i + 16), 0x00750533]
private def bumpCode : List (BitVec 32) := [0x7f858593]
private def shift2Code : List (BitVec 32) := [0x00139393]
private def tail1Code : List (BitVec 32) := [0x00853303, 0x43f35413, 0x0065b023, 0x0085b423, 0x0085b823, 0x00000513, 0x00000073]
private def tail2Code : List (BitVec 32) := [0x00853303, 0x01053403, 0x43f45493, 0x0065b023, 0x0085b423, 0x0095b823, 0x00000513, 0x00000073]

private def p1A : List (BitVec 32) := (List.range 85).flatMap step1Code
private def p1B : List (BitVec 32) := (List.range 85).flatMap step1Code
private def p1C : List (BitVec 32) := (List.range 85).flatMap step1Code
private def p2A : List (BitVec 32) := (List.range 85).flatMap step2Code
private def p2B : List (BitVec 32) := (List.range 85).flatMap step2Code
private def p2C : List (BitVec 32) := (List.range 85).flatMap step2Code

def image : Riscv.Image :=
  { code := preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code, data := [] }

private theorem p1A_len : p1A.length = 510 := by
  unfold p1A; rw [length_flatMap_const 6 step1Code (fun _ => rfl)]
private theorem p1B_len : p1B.length = 510 := by
  unfold p1B; rw [length_flatMap_const 6 step1Code (fun _ => rfl)]
private theorem p1C_len : p1C.length = 510 := by
  unfold p1C; rw [length_flatMap_const 6 step1Code (fun _ => rfl)]
private theorem p2A_len : p2A.length = 595 := by
  unfold p2A; rw [length_flatMap_const 7 step2Code (fun _ => rfl)]
private theorem p2B_len : p2B.length = 595 := by
  unfold p2B; rw [length_flatMap_const 7 step2Code (fun _ => rfl)]
private theorem p2C_len : p2C.length = 595 := by
  unfold p2C; rw [length_flatMap_const 7 step2Code (fun _ => rfl)]
private theorem bump_len : bumpCode.length = 1 := rfl
private theorem pre_len : preCode.length = 5 := rfl
private theorem shift2_len : shift2Code.length = 1 := rfl
private theorem tail1_len : tail1Code.length = 7 := rfl
private theorem tail2_len : tail2Code.length = 8 := rfl

private theorem image_code_len : image.code.length = 3342 := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code).length = 3342
  simp only [List.length_append, pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len, tail2_len]

private theorem get_pre (r : Nat) (hr : r < 5) : image.code[r]? = preCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]

private theorem get_p1A (i r : Nat) (hi : i < 85) (hr : r < 6) :
    image.code[5 + 6 * i + r]? = (step1Code i)[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[5 + 6 * i + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 5 + 6 * i + r - (preCode).length = 6 * i + r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]
  exact getElem?_flatMap_const 6 step1Code (fun _ => rfl) 85 i r hi hr

private theorem get_p1b1 (r : Nat) (hr : r < 1) : image.code[515 + r]? = bumpCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[515 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 515 + r - (preCode ++ p1A).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_p1B (j r : Nat) (hj : j < 85) (hr : r < 6) :
    image.code[516 + 6 * j + r]? = (step1Code j)[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[516 + 6 * j + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 516 + 6 * j + r - (preCode ++ p1A ++ bumpCode).length = 6 * j + r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]
  exact getElem?_flatMap_const 6 step1Code (fun _ => rfl) 85 j r hj hr

private theorem get_p1b2 (r : Nat) (hr : r < 1) : image.code[1026 + r]? = bumpCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[1026 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 1026 + r - (preCode ++ p1A ++ bumpCode ++ p1B).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_p1C (j r : Nat) (hj : j < 85) (hr : r < 6) :
    image.code[1027 + 6 * j + r]? = (step1Code j)[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[1027 + 6 * j + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 1027 + 6 * j + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode).length = 6 * j + r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]
  exact getElem?_flatMap_const 6 step1Code (fun _ => rfl) 85 j r hj hr

private theorem get_p1b3 (r : Nat) (hr : r < 1) : image.code[1537 + r]? = bumpCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[1537 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 1537 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_tail1 (r : Nat) (hr : r < 7) : image.code[1538 + r]? = tail1Code[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[1538 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 1538 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_shift2 (r : Nat) (hr : r < 1) : image.code[1545 + r]? = shift2Code[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[1545 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 1545 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_p2A (i r : Nat) (hi : i < 85) (hr : r < 7) :
    image.code[1546 + 7 * i + r]? = (step2Code i)[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[1546 + 7 * i + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 1546 + 7 * i + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code).length = 7 * i + r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]
  exact getElem?_flatMap_const 7 step2Code (fun _ => rfl) 85 i r hi hr

private theorem get_p2b1 (r : Nat) (hr : r < 1) : image.code[2141 + r]? = bumpCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[2141 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 2141 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_p2B (j r : Nat) (hj : j < 85) (hr : r < 7) :
    image.code[2142 + 7 * j + r]? = (step2Code j)[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[2142 + 7 * j + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 2142 + 7 * j + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode).length = 7 * j + r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]
  exact getElem?_flatMap_const 7 step2Code (fun _ => rfl) 85 j r hj hr

private theorem get_p2b2 (r : Nat) (hr : r < 1) : image.code[2737 + r]? = bumpCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[2737 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 2737 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_p2C (j r : Nat) (hj : j < 85) (hr : r < 7) :
    image.code[2738 + 7 * j + r]? = (step2Code j)[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[2738 + 7 * j + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 2738 + 7 * j + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode).length = 7 * j + r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]
  exact getElem?_flatMap_const 7 step2Code (fun _ => rfl) 85 j r hj hr

private theorem get_p2b3 (r : Nat) (hr : r < 1) : image.code[3333 + r]? = bumpCode[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[3333 + r]? = _
  rw [List.getElem?_append_left (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 3333 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

private theorem get_tail2 (r : Nat) (hr : r < 8) : image.code[3334 + r]? = tail2Code[r]? := by
  change (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode ++ tail2Code)[3334 + r]? = _
  rw [List.getElem?_append_right (by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega)]
  rw [show 3334 + r - (preCode ++ p1A ++ bumpCode ++ p1B ++ bumpCode ++ p1C ++ bumpCode ++ tail1Code ++ shift2Code ++ p2A ++ bumpCode ++ p2B ++ bumpCode ++ p2C ++ bumpCode).length = r by simp [pre_len, p1A_len, p1B_len, p1C_len, p2A_len, p2B_len, p2C_len, bump_len, shift2_len, tail1_len]; try omega]

theorem code_nonempty : 0 < image.code.length := by
  rw [image_code_len]; decide

private theorem image_byteSize : image.byteSize = 13368 := by
  unfold Riscv.Image.byteSize
  rw [image_code_len]
  rfl


private theorem decode_sdX6_24 (i : Nat) (hi : i < 85) :
    decodeInstruction (encSd 6 (24 * i)) = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (24 * i)))) := by
  interval_cases i <;> rfl
private theorem decode_sdX8_24_8 (i : Nat) (hi : i < 85) :
    decodeInstruction (encSd 8 (24 * i + 8)) = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (24 * i + 8)))) := by
  interval_cases i <;> rfl
private theorem decode_sdX8_24_16 (i : Nat) (hi : i < 85) :
    decodeInstruction (encSd 8 (24 * i + 16)) = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (24 * i + 16)))) := by
  interval_cases i <;> rfl
private theorem decode_sdX9_24_16 (i : Nat) (hi : i < 85) :
    decodeInstruction (encSd 9 (24 * i + 16)) = some (.base (.SD .x11 .x9 (BitVec.ofNat 12 (24 * i + 16)))) := by
  interval_cases i <;> rfl

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 188) : inputLimbs p = 1 := by
  have h : ∀ q : Nat, q ≤ 188 → 0 < q → inputLimbs q = 1 := by decide
  exact h p hp hp1

private theorem inputLimbs_eq_two {p : Nat} (hp : 189 ≤ p) (hpn : p ≤ 256) : inputLimbs p = 2 := by
  have h : ∀ q : Nat, q ≤ 256 → 189 ≤ q → inputLimbs q = 2 := by decide
  exact h p hpn hp

private theorem outputLimbs_eq_three {p : Nat} (hp1 : 0 < p) (hpn : p ≤ 256) :
    outputLimbs p 1267650600228229401496703205376 1 = 3 := by
  have h : ∀ q : Nat, q ≤ 256 → 0 < q → outputLimbs q 1267650600228229401496703205376 1 = 3 := by decide
  exact h p hpn hp1

private theorem entryBits_le_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 188) :
    riscvDimensionEntryBits p ≤ 63 := by
  have h : ∀ q : Nat, q ≤ 188 → 0 < q → riscvDimensionEntryBits q ≤ 63 := by decide
  exact h p hp hp1

private theorem entryBits_le_two {p : Nat} (hpn : p ≤ 256) :
    riscvDimensionEntryBits p ≤ 80 := by
  have h : ∀ q : Nat, q ≤ 256 → riscvDimensionEntryBits q ≤ 80 := by decide
  exact h p hpn

theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256) :
    DimensionLayoutValid p k image 8546880 1267650600228229401496703205376 1 := by
  have hp1 : 0 < p := by omega
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hdb : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) ≤ Riscv.dataBase image := by
    unfold Riscv.dataBase; change _ ≤ Riscv.MEMORY_BYTES - 8 * 0; decide
  have hwb : WORD_BITS = 64 := rfl
  have ow := outputLimbs_eq_three hp1 hp
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [image_byteSize, hwb, ow]
  dsimp only
  by_cases hpe : p ≤ 188
  · rw [inputLimbs_eq_one hp1 hpe]; try dsimp only
    refine ⟨by decide, by omega, by omega⟩
  · rw [inputLimbs_eq_two (by omega) hp]; try dsimp only
    refine ⟨by decide, by omega, by omega⟩

theorem short_col0_tight {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 1267650600228229401496703205376 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  have eb : riscvDimensionEntryBits p ≤ 80 := entryBits_le_two hp
  have : NeZero k := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hzero i))
  · refine ⟨fun j => if j.val = 0 then 1 else 0, fun i => ?_⟩
    simp [Finset.sum_ite_eq']
  · unfold HermiteLengthBound squaredNorm
    have hdet_pos : (0 : ℝ) < (|basis.det| : ℝ) := by
      exact_mod_cast abs_pos.mpr hdet
    have hdet_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) := by
      have : (1 : Int) ≤ |basis.det| := Int.one_le_abs hdet
      exact_mod_cast this
    have hrhs_nn : (0 : ℝ) ≤ ((1267650600228229401496703205376 : Nat) : ℝ) / ((1 : Nat) : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
    have hM (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ 1208925819614629174706175 :=
      Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hentries i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb))
    have hpow_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
      Real.one_le_rpow hdet_ge1 (by positivity)
    have hsum : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 256 * (1208925819614629174706175 : ℝ) ^ 2 := by
      have hle_k : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i : Fin k, (1208925819614629174706175 : Int) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_k
      have hle_n : (k : Int) * 1208925819614629174706175 ^ 2 ≤ 256 * 1208925819614629174706175 ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 256 by omega)) (by positivity)
      exact_mod_cast le_trans hle_k hle_n
    have hgamma_sq : (256 : ℝ) * (1208925819614629174706175 : ℝ) ^ 2 ≤ ((1267650600228229401496703205376 : ℝ) / (1 : ℝ)) ^ 2 := by norm_num
    have hgamma_nn : (0 : ℝ) ≤ ((1267650600228229401496703205376 : ℝ) / (1 : ℝ)) ^ 2 := by positivity
    calc ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ)
        ≤ (256 : ℝ) * (1208925819614629174706175 : ℝ) ^ 2 := hsum
      _ ≤ ((1267650600228229401496703205376 : ℝ) / (1 : ℝ)) ^ 2 := hgamma_sq
      _ = ((1267650600228229401496703205376 : ℝ) / (1 : ℝ)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ ((1267650600228229401496703205376 : ℝ) / (1 : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
          mul_le_mul_of_nonneg_left hpow_ge1 hgamma_nn

private theorem permits_aligned_in_total {p k addr : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256)
    (halign : addr % 8 = 0)
    (hlo : DIMENSION_INPUT_BASE ≤ addr)
    (hhi : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256)) :
    (dimensionRegions p k image 8546880 1267650600228229401496703205376 1).permits image addr 8 false = true ∧
    (dimensionRegions p k image 8546880 1267650600228229401496703205376 1).permits image addr 8 true = true := by
  have hp1 : 0 < p := by omega
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hwb : WORD_BITS = 64 := rfl
  have ow := outputLimbs_eq_three hp1 hp
  unfold MemoryRegions.permits regionContains dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [image_byteSize, hwb, ow]; dsimp only
  by_cases hpe : p ≤ 188
  · rw [inputLimbs_eq_one hp1 hpe]; try dsimp only
    by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
    · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * k * 3
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact ⟨by omega, h2⟩)
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact ⟨by omega, by omega⟩)
  · rw [inputLimbs_eq_two (by omega) hp]; try dsimp only
    by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
    · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) + 8 * k * 3
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact ⟨by omega, h2⟩)
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact ⟨by omega, by omega⟩)


set_option maxHeartbeats 2000000 in
private theorem h_step1_perm (p k row dstOff j : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 188)
    (hrow : row < 256) (hj : j < 85) (hdo_mod : dstOff % 8 = 0) (hdo : dstOff + 24 * j + 24 ≤ 6144) :
    let dst := riscvDimensionOutputBase p k
    let src := DIMENSION_INPUT_BASE + row * (8 * k)
    let regs := dimensionRegions p k image 8546880 1267650600228229401496703205376 1
    word src + signExtend12 8 = word (src + 8) ∧
    word (dst + dstOff) + signExtend12 (BitVec.ofNat 12 (24 * j)) = word (dst + dstOff + 24 * j) ∧
    word (dst + dstOff) + signExtend12 (BitVec.ofNat 12 (24 * j + 8)) = word (dst + dstOff + 24 * j + 8) ∧
    word (dst + dstOff) + signExtend12 (BitVec.ofNat 12 (24 * j + 16)) = word (dst + dstOff + 24 * j + 16) ∧
    accessValid (word (src + 8)) 8 = true ∧
    accessValid (word (dst + dstOff + 24 * j)) 8 = true ∧
    accessValid (word (dst + dstOff + 24 * j + 8)) 8 = true ∧
    accessValid (word (dst + dstOff + 24 * j + 16)) 8 = true ∧
    regs.permits image (word (src + 8)).toNat 8 false = true ∧
    regs.permits image (word (dst + dstOff + 24 * j)).toNat 8 true = true ∧
    regs.permits image (word (dst + dstOff + 24 * j + 8)).toNat 8 true = true ∧
    regs.permits image (word (dst + dstOff + 24 * j + 16)).toNat 8 true = true := by
  intro dst src regs
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hsrc_le : row * (8 * k) ≤ 255 * (8 * 256) := by
    have h1 : row ≤ 255 := by omega
    have h2 : 8 * k ≤ 8 * 256 := by omega
    exact Nat.mul_le_mul h1 h2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) ≤ MEMORY_BYTES := by decide
  have hlt64 : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) < 2 ^ 64 := by decide
  have hsrc_hi : src + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by omega
  have hdst_hi : dst + dstOff + 24 * j + 16 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by omega
  have htn_src : (word (src + 8)).toNat = src + 8 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn0 : (word (dst + dstOff + 24 * j)).toNat = dst + dstOff + 24 * j := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn1 : (word (dst + dstOff + 24 * j + 8)).toNat = dst + dstOff + 24 * j + 8 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn2 : (word (dst + dstOff + 24 * j + 16)).toNat = dst + dstOff + 24 * j + 16 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbase_mod : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hrow_mod : (row * (8 * k)) % 8 = 0 := by
    rw [show row * (8 * k) = 8 * (row * k) by ring]; exact Nat.mul_mod_right 8 _
  have hsrc_mod : (src + 8) % 8 = 0 := by dsimp only [src]; omega
  have hdst_m : dst % 8 = 0 := by rw [hdst_eq]; omega
  have hdst_m0 : (dst + dstOff + 24 * j) % 8 = 0 := by rw [hdst_eq]; omega
  have hdst_m1 : (dst + dstOff + 24 * j + 8) % 8 = 0 := by rw [Nat.add_mod, hdst_m0]
  have hdst_m2 : (dst + dstOff + 24 * j + 16) % 8 = 0 := by rw [Nat.add_mod, hdst_m0]
  have hse8 : signExtend12 8 = word 8 := signExtend12_ofNat_small 8 (by omega)
  have hse0 : signExtend12 (BitVec.ofNat 12 (24 * j)) = word (24 * j) := signExtend12_ofNat_small _ (by omega)
  have hse1 : signExtend12 (BitVec.ofNat 12 (24 * j + 8)) = word (24 * j + 8) := signExtend12_ofNat_small _ (by omega)
  have hse2 : signExtend12 (BitVec.ofNat 12 (24 * j + 16)) = word (24 * j + 16) := signExtend12_ofNat_small _ (by omega)
  have hdst_ge : DIMENSION_INPUT_BASE ≤ dst := by rw [hdst_eq]; exact Nat.le_add_right _ _
  have hsrc_ge : DIMENSION_INPUT_BASE ≤ src + 8 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hsrc_ge1 : DIMENSION_INPUT_BASE ≤ src + 16 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hdst_ge0 : DIMENSION_INPUT_BASE ≤ dst + dstOff + 24 * j := Nat.le_trans hdst_ge (Nat.le_trans (Nat.le_add_right dst dstOff) (Nat.le_add_right _ _))
  have hdst_ge1 : DIMENSION_INPUT_BASE ≤ dst + dstOff + 24 * j + 8 := Nat.le_trans hdst_ge0 (Nat.le_add_right _ _)
  have hdst_ge2 : DIMENSION_INPUT_BASE ≤ dst + dstOff + 24 * j + 16 := Nat.le_trans hdst_ge0 (Nat.le_add_right _ _)
  have hdst_hi0 : dst + dstOff + 24 * j + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by
    rw [hdst_eq]; rw [hdst_eq] at hdst_hi; omega
  have hdst_hi1 : dst + dstOff + 24 * j + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by
    rw [hdst_eq]; rw [hdst_eq] at hdst_hi; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_small 8 (by omega)]; unfold word; rw [← BitVec.ofNat_add]
  · rw [hse0]; unfold word; rw [← BitVec.ofNat_add]
  · rw [hse1]; unfold word; rw [← BitVec.ofNat_add, show dst + dstOff + (24 * j + 8) = dst + dstOff + 24 * j + 8 by omega]
  · rw [hse2]; unfold word; rw [← BitVec.ofNat_add, show dst + dstOff + (24 * j + 16) = dst + dstOff + 24 * j + 16 by omega]
  · exact accessValid_of_bounds _ hsrc_mod (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hdst_m0 (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hdst_m1 (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hdst_m2 (le_trans (by omega) hmem_hi)
  · rw [htn_src]; exact (permits_aligned_in_total hk hkp (by omega) hsrc_mod hsrc_ge hsrc_hi).1
  · rw [htn0]; exact (permits_aligned_in_total hk hkp (by omega) hdst_m0 hdst_ge0 hdst_hi0).2
  · rw [htn1]; exact (permits_aligned_in_total hk hkp (by omega) hdst_m1 hdst_ge1 hdst_hi1).2
  · rw [htn2]; exact (permits_aligned_in_total hk hkp (by omega) hdst_m2 hdst_ge2 hdst_hi).2

set_option maxHeartbeats 2000000 in
private theorem h_step2_perm (p k row dstOff j : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256) (hp2 : 189 ≤ p)
    (hrow : row < 256) (hj : j < 85) (hdo_mod : dstOff % 8 = 0) (hdo : dstOff + 24 * j + 24 ≤ 6144) :
    let dst := riscvDimensionOutputBase p k
    let src := DIMENSION_INPUT_BASE + row * (16 * k)
    let regs := dimensionRegions p k image 8546880 1267650600228229401496703205376 1
    word src + signExtend12 8 = word (src + 8) ∧
    word src + signExtend12 16 = word (src + 16) ∧
    word (dst + dstOff) + signExtend12 (BitVec.ofNat 12 (24 * j)) = word (dst + dstOff + 24 * j) ∧
    word (dst + dstOff) + signExtend12 (BitVec.ofNat 12 (24 * j + 8)) = word (dst + dstOff + 24 * j + 8) ∧
    word (dst + dstOff) + signExtend12 (BitVec.ofNat 12 (24 * j + 16)) = word (dst + dstOff + 24 * j + 16) ∧
    accessValid (word (src + 8)) 8 = true ∧
    accessValid (word (src + 16)) 8 = true ∧
    accessValid (word (dst + dstOff + 24 * j)) 8 = true ∧
    accessValid (word (dst + dstOff + 24 * j + 8)) 8 = true ∧
    accessValid (word (dst + dstOff + 24 * j + 16)) 8 = true ∧
    regs.permits image (word (src + 8)).toNat 8 false = true ∧
    regs.permits image (word (src + 16)).toNat 8 false = true ∧
    regs.permits image (word (dst + dstOff + 24 * j)).toNat 8 true = true ∧
    regs.permits image (word (dst + dstOff + 24 * j + 8)).toNat 8 true = true ∧
    regs.permits image (word (dst + dstOff + 24 * j + 16)).toNat 8 true = true := by
  intro dst src regs
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_two hp2 hp
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) := by
    dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]
  have hsrc_le : row * (16 * k) ≤ 255 * (16 * 256) := by
    have h1 : row ≤ 255 := by omega
    have h2 : 16 * k ≤ 16 * 256 := by omega
    exact Nat.mul_le_mul h1 h2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) ≤ MEMORY_BYTES := by decide
  have hlt64 : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) < 2 ^ 64 := by decide
  have hsrc_hi : src + 16 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by omega
  have hdst_hi : dst + dstOff + 24 * j + 16 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by omega
  have htn_src : (word (src + 8)).toNat = src + 8 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn_src1 : (word (src + 16)).toNat = src + 16 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn0 : (word (dst + dstOff + 24 * j)).toNat = dst + dstOff + 24 * j := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn1 : (word (dst + dstOff + 24 * j + 8)).toNat = dst + dstOff + 24 * j + 8 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htn2 : (word (dst + dstOff + 24 * j + 16)).toNat = dst + dstOff + 24 * j + 16 := by
    unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbase_mod : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hrow_mod : (row * (16 * k)) % 8 = 0 := by
    rw [show row * (16 * k) = 8 * (row * (2 * k)) by ring]; exact Nat.mul_mod_right 8 _
  have hsrc_mod : (src + 8) % 8 = 0 := by dsimp only [src]; omega
  have hsrc_mod1 : (src + 16) % 8 = 0 := by dsimp only [src]; omega
  have hdst_m : dst % 8 = 0 := by rw [hdst_eq]; omega
  have hdst_m0 : (dst + dstOff + 24 * j) % 8 = 0 := by rw [hdst_eq]; omega
  have hdst_m1 : (dst + dstOff + 24 * j + 8) % 8 = 0 := by rw [Nat.add_mod, hdst_m0]
  have hdst_m2 : (dst + dstOff + 24 * j + 16) % 8 = 0 := by rw [Nat.add_mod, hdst_m0]
  have hse8 : signExtend12 8 = word 8 := signExtend12_ofNat_small 8 (by omega)
  have hse16 : signExtend12 16 = word 16 := signExtend12_ofNat_small 16 (by omega)
  have hse0 : signExtend12 (BitVec.ofNat 12 (24 * j)) = word (24 * j) := signExtend12_ofNat_small _ (by omega)
  have hse1 : signExtend12 (BitVec.ofNat 12 (24 * j + 8)) = word (24 * j + 8) := signExtend12_ofNat_small _ (by omega)
  have hse2 : signExtend12 (BitVec.ofNat 12 (24 * j + 16)) = word (24 * j + 16) := signExtend12_ofNat_small _ (by omega)
  have hdst_ge : DIMENSION_INPUT_BASE ≤ dst := by rw [hdst_eq]; exact Nat.le_add_right _ _
  have hsrc_ge : DIMENSION_INPUT_BASE ≤ src + 8 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hsrc_ge1 : DIMENSION_INPUT_BASE ≤ src + 16 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hdst_ge0 : DIMENSION_INPUT_BASE ≤ dst + dstOff + 24 * j := Nat.le_trans hdst_ge (Nat.le_trans (Nat.le_add_right dst dstOff) (Nat.le_add_right _ _))
  have hdst_ge1 : DIMENSION_INPUT_BASE ≤ dst + dstOff + 24 * j + 8 := Nat.le_trans hdst_ge0 (Nat.le_add_right _ _)
  have hdst_ge2 : DIMENSION_INPUT_BASE ≤ dst + dstOff + 24 * j + 16 := Nat.le_trans hdst_ge0 (Nat.le_add_right _ _)
  have hdst_hi0 : dst + dstOff + 24 * j + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by
    rw [hdst_eq]; rw [hdst_eq] at hdst_hi; omega
  have hdst_hi1 : dst + dstOff + 24 * j + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 2 * 256 * 256 + 3 * 256) := by
    rw [hdst_eq]; rw [hdst_eq] at hdst_hi; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_small 8 (by omega)]; unfold word; rw [← BitVec.ofNat_add]
  · rw [show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, signExtend12_ofNat_small 16 (by omega)]; unfold word; rw [← BitVec.ofNat_add]
  · rw [hse0]; unfold word; rw [← BitVec.ofNat_add]
  · rw [hse1]; unfold word; rw [← BitVec.ofNat_add, show dst + dstOff + (24 * j + 8) = dst + dstOff + 24 * j + 8 by omega]
  · rw [hse2]; unfold word; rw [← BitVec.ofNat_add, show dst + dstOff + (24 * j + 16) = dst + dstOff + 24 * j + 16 by omega]
  · exact accessValid_of_bounds _ hsrc_mod (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hsrc_mod1 (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hdst_m0 (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hdst_m1 (le_trans (by omega) hmem_hi)
  · exact accessValid_of_bounds _ hdst_m2 (le_trans (by omega) hmem_hi)
  · rw [htn_src]; exact (permits_aligned_in_total hk hkp hp hsrc_mod hsrc_ge (by dsimp only [src]; omega)).1
  · rw [htn_src1]; exact (permits_aligned_in_total hk hkp hp hsrc_mod1 hsrc_ge1 hsrc_hi).1
  · rw [htn0]; exact (permits_aligned_in_total hk hkp hp hdst_m0 hdst_ge0 hdst_hi0).2
  · rw [htn1]; exact (permits_aligned_in_total hk hkp hp hdst_m1 hdst_ge1 hdst_hi1).2
  · rw [htn2]; exact (permits_aligned_in_total hk hkp hp hdst_m2 hdst_ge2 hdst_hi).2

private theorem run_copy1_step {regs : MemoryRegions} {s : State} {idx src dst off stride : Nat}
    (hb0 : idx < 2 ^ 40) (hb1 : idx + 1 < 2 ^ 40) (hb2 : idx + 2 < 2 ^ 40)
    (hb3 : idx + 3 < 2 ^ 40) (hb4 : idx + 4 < 2 ^ 40) (hb5 : idx + 5 < 2 ^ 40)
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 16)))))
    (hdec5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)))
    (hpc   : s.pc = word (4096 + 4 * idx))
    (hx5   : s.getReg .x5  = 1#64)
    (hsrc  : s.getReg .x10 = word src)
    (hdst  : s.getReg .x11 = word dst)
    (hstr  : s.getReg .x7  = word stride)
    (hsrc8 : word src + signExtend12 8 = word (src + 8))
    (hdst0 : word dst + signExtend12 (BitVec.ofNat 12 off) = word (dst + off))
    (hdst1 : word dst + signExtend12 (BitVec.ofNat 12 (off + 8)) = word (dst + off + 8))
    (hdst2 : word dst + signExtend12 (BitVec.ofNat 12 (off + 16)) = word (dst + off + 16))
    (hne01 : word (dst + off) ≠ word (dst + off + 8))
    (hne02 : word (dst + off) ≠ word (dst + off + 16))
    (hne12 : word (dst + off + 8) ≠ word (dst + off + 16))
    (hvalS : accessValid (word (src + 8)) 8 = true)
    (hval0 : accessValid (word (dst + off)) 8 = true)
    (hval1 : accessValid (word (dst + off + 8)) 8 = true)
    (hval2 : accessValid (word (dst + off + 16)) 8 = true)
    (hprmS : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprm0 : regs.permits image (word (dst + off)).toNat 8 true = true)
    (hprm1 : regs.permits image (word (dst + off + 8)).toNat 8 true = true)
    (hprm2 : regs.permits image (word (dst + off + 16)).toNat 8 true = true) :
    ∃ s' : State,
      GuardedRuns regs image s s' 6 6 ∧
      s'.pc = word (4096 + 4 * (idx + 6)) ∧
      s'.getReg .x5  = 1#64 ∧
      s'.getReg .x10 = word (src + stride) ∧
      s'.getReg .x11 = word dst ∧
      s'.getReg .x7  = word stride ∧
      s'.getMem (word (dst + off)) = s.getMem (word (src + 8)) ∧
      s'.getMem (word (dst + off + 8)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
      s'.getMem (word (dst + off + 16)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
      (∀ a : Word, a ≠ word (dst + off) → a ≠ word (dst + off + 8) → a ≠ word (dst + off + 16) → s'.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
  let s3 := execInstrBr s2 (.SD .x11 .x6 (BitVec.ofNat 12 off))
  let s4 := execInstrBr s3 (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))
  let s5 := execInstrBr s4 (.SD .x11 .x8 (BitVec.ofNat 12 (off + 16)))
  let s6 := execInstrBr s5 (.ADD .x10 .x10 .x7)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x6 .x10 8)) hb0 hpc hdec0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step idx
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 (idx + 1) (.base (.SRAI .x8 .x6 63)) hb1 pc1 hdec1) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * (idx + 2)) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step (idx + 1)
  have hx11_2 : s2.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 (idx + 2) (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))) hb2 pc2 hdec2)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_2, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_2, hdst0, hval0, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * (idx + 3)) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step (idx + 2)
  have hx11_3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_2]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 (idx + 3) (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))) hb3 pc3 hdec3)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_3, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_3, hdst1, hval1, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * (idx + 4)) := by change s3.pc + 4#64 = _; rw [pc3]; exact pc_step (idx + 3)
  have hx11_4 : s4.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_3]
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 (idx + 4) (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 16)))) hb4 pc4 hdec4)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_4, hdst2]; exact hprm2)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_4, hdst2, hval2, ite_true, s5])
  have pc5 : s5.pc = word (4096 + 4 * (idx + 5)) := by change s4.pc + 4#64 = _; rw [pc4]; exact pc_step (idx + 4)
  have g5 : GuardedRuns regs image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 (idx + 5) (.base (.ADD .x10 .x10 .x7)) hb5 pc5 hdec5) rfl rfl
  have pc6 : s6.pc = word (4096 + 4 * (idx + 6)) := by change s5.pc + 4#64 = _; rw [pc5]; exact pc_step (idx + 5)
  have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
    dsimp only [s1, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
  have hx6_2 : s2.getReg .x6 = s.getMem (word (src + 8)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx6_1]
  have hx8_2 : s2.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    dsimp only [s2, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx6_1]; rfl
  have hx8_3 : s3.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    rw [getReg_exec_SD, hx8_2]
  have hx8_4 : s4.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    rw [getReg_exec_SD, hx8_3]
  have hm_s3 (a : Word) : s3.getMem a = if a = word (dst + off) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hx11_2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + off + 8) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
    rw [getMem_exec_SD, hx11_3, hdst1, hx8_3]
  have hm_s5 (a : Word) : s5.getMem a = if a = word (dst + off + 16) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s4.getMem a := by
    rw [getMem_exec_SD, hx11_4, hdst2, hx8_4]
  have hm_s6 (a : Word) : s6.getMem a = s5.getMem a := getMem_exec_ADD _ _ _ _ _
  have hreg_step (r : Reg) (hr6 : r ≠ .x6) (hr8 : r ≠ .x8) : s5.getReg r = s.getReg r := by
    rw [getReg_exec_SD, getReg_exec_SD, getReg_exec_SD, getReg_exec_SRAI _ _ _ _ _ hr8, getReg_exec_LD _ _ _ _ _ hr6]
  refine ⟨s6, ((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5, pc6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x5 (by decide) (by decide), hx5]
  · dsimp only [s6, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide),
      hreg_step .x10 (by decide) (by decide), hreg_step .x7 (by decide) (by decide),
      hsrc, hstr, word, BitVec.ofNat_add]
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x11 (by decide) (by decide), hdst]
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x7 (by decide) (by decide), hstr]
  · rw [hm_s6, hm_s5, if_neg hne02, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
  · rw [hm_s6, hm_s5, if_neg hne12, hm_s4, if_pos rfl]
  · rw [hm_s6, hm_s5, if_pos rfl]
  · intro a hne0 hne1 hne2
    rw [hm_s6, hm_s5, if_neg hne2, hm_s4, if_neg hne1, hm_s3, if_neg hne0]


private theorem run_copy2_step {regs : MemoryRegions} {s : State} {idx src dst off stride : Nat}
    (hb0 : idx < 2 ^ 40) (hb1 : idx + 1 < 2 ^ 40) (hb2 : idx + 2 < 2 ^ 40)
    (hb3 : idx + 3 < 2 ^ 40) (hb4 : idx + 4 < 2 ^ 40) (hb5 : idx + 5 < 2 ^ 40) (hb6 : idx + 6 < 2 ^ 40)
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.LD .x8 .x10 16)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRAI .x9 .x8 63)))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))))
    (hdec5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 16)))))
    (hdec6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)))
    (hpc   : s.pc = word (4096 + 4 * idx))
    (hx5   : s.getReg .x5  = 1#64)
    (hsrc  : s.getReg .x10 = word src)
    (hdst  : s.getReg .x11 = word dst)
    (hstr  : s.getReg .x7  = word stride)
    (hsrc8 : word src + signExtend12 8 = word (src + 8))
    (hsrc16 : word src + signExtend12 16 = word (src + 16))
    (hdst0 : word dst + signExtend12 (BitVec.ofNat 12 off) = word (dst + off))
    (hdst1 : word dst + signExtend12 (BitVec.ofNat 12 (off + 8)) = word (dst + off + 8))
    (hdst2 : word dst + signExtend12 (BitVec.ofNat 12 (off + 16)) = word (dst + off + 16))
    (hne01 : word (dst + off) ≠ word (dst + off + 8))
    (hne02 : word (dst + off) ≠ word (dst + off + 16))
    (hne12 : word (dst + off + 8) ≠ word (dst + off + 16))
    (hvalS : accessValid (word (src + 8)) 8 = true)
    (hvalS1 : accessValid (word (src + 16)) 8 = true)
    (hval0 : accessValid (word (dst + off)) 8 = true)
    (hval1 : accessValid (word (dst + off + 8)) 8 = true)
    (hval2 : accessValid (word (dst + off + 16)) 8 = true)
    (hprmS : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprmS1 : regs.permits image (word (src + 16)).toNat 8 false = true)
    (hprm0 : regs.permits image (word (dst + off)).toNat 8 true = true)
    (hprm1 : regs.permits image (word (dst + off + 8)).toNat 8 true = true)
    (hprm2 : regs.permits image (word (dst + off + 16)).toNat 8 true = true) :
    ∃ s' : State,
      GuardedRuns regs image s s' 7 7 ∧
      s'.pc = word (4096 + 4 * (idx + 7)) ∧
      s'.getReg .x5  = 1#64 ∧
      s'.getReg .x10 = word (src + stride) ∧
      s'.getReg .x11 = word dst ∧
      s'.getReg .x7  = word stride ∧
      s'.getMem (word (dst + off)) = s.getMem (word (src + 8)) ∧
      s'.getMem (word (dst + off + 8)) = s.getMem (word (src + 16)) ∧
      s'.getMem (word (dst + off + 16)) = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 ∧
      (∀ a : Word, a ≠ word (dst + off) → a ≠ word (dst + off + 8) → a ≠ word (dst + off + 16) → s'.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.SRAI .x9 .x8 63)
  let s4 := execInstrBr s3 (.SD .x11 .x6 (BitVec.ofNat 12 off))
  let s5 := execInstrBr s4 (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))
  let s6 := execInstrBr s5 (.SD .x11 .x9 (BitVec.ofNat 12 (off + 16)))
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x7)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x6 .x10 8)) hb0 hpc hdec0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step idx
  have hx10_1 : s1.getReg .x10 = word src := by rw [getReg_exec_LD _ _ _ _ _ (by decide), hsrc]
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 (idx + 1) (.base (.LD .x8 .x10 16)) hb1 pc1 hdec1)
      (by simp only [instructionMemoryAllowed, memAccess, hx10_1, hsrc16]; exact hprmS1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx10_1, hsrc16, hvalS1, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * (idx + 2)) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step (idx + 1)
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 (idx + 2) (.base (.SRAI .x9 .x8 63)) hb2 pc2 hdec2) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * (idx + 3)) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step (idx + 2)
  have hx11_3 : s3.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 (idx + 3) (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))) hb3 pc3 hdec3)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_3, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_3, hdst0, hval0, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * (idx + 4)) := by change s3.pc + 4#64 = _; rw [pc3]; exact pc_step (idx + 3)
  have hx11_4 : s4.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_3]
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 (idx + 4) (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))) hb4 pc4 hdec4)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_4, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_4, hdst1, hval1, ite_true, s5])
  have pc5 : s5.pc = word (4096 + 4 * (idx + 5)) := by change s4.pc + 4#64 = _; rw [pc4]; exact pc_step (idx + 4)
  have hx11_5 : s5.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_4]
  have g5 : GuardedRuns regs image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 (idx + 5) (.base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 16)))) hb5 pc5 hdec5)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_5, hdst2]; exact hprm2)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_5, hdst2, hval2, ite_true, s6])
  have pc6 : s6.pc = word (4096 + 4 * (idx + 6)) := by change s5.pc + 4#64 = _; rw [pc5]; exact pc_step (idx + 5)
  have g6 : GuardedRuns regs image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 (idx + 6) (.base (.ADD .x10 .x10 .x7)) hb6 pc6 hdec6) rfl rfl
  have pc7 : s7.pc = word (4096 + 4 * (idx + 7)) := by change s6.pc + 4#64 = _; rw [pc6]; exact pc_step (idx + 6)
  have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
    dsimp only [s1, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
  have hx6_3 : s3.getReg .x6 = s.getMem (word (src + 8)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx6_1]
  have hx8_2 : s2.getReg .x8 = s.getMem (word (src + 16)) := by
    dsimp only [s2, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx10_1, hsrc16, getMem_exec_LD]
  have hx8_3 : s3.getReg .x8 = s.getMem (word (src + 16)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx8_2]
  have hx8_4 : s4.getReg .x8 = s.getMem (word (src + 16)) := by rw [getReg_exec_SD, hx8_3]
  have hx9_3 : s3.getReg .x9 = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 := by
    dsimp only [s3, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx8_2]; rfl
  have hx9_4 : s4.getReg .x9 = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 := by rw [getReg_exec_SD, hx9_3]
  have hx9_5 : s5.getReg .x9 = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 := by rw [getReg_exec_SD, hx9_4]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + off) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hx11_3, hdst0, hx6_3, getMem_exec_SRAI, getMem_exec_LD, getMem_exec_LD]
  have hm_s5 (a : Word) : s5.getMem a = if a = word (dst + off + 8) then s.getMem (word (src + 16)) else s4.getMem a := by
    rw [getMem_exec_SD, hx11_4, hdst1, hx8_4]
  have hm_s6 (a : Word) : s6.getMem a = if a = word (dst + off + 16) then BitVec.sshiftRight (s.getMem (word (src + 16))) 63 else s5.getMem a := by
    rw [getMem_exec_SD, hx11_5, hdst2, hx9_5]
  have hm_s7 (a : Word) : s7.getMem a = s6.getMem a := getMem_exec_ADD _ _ _ _ _
  have hreg_step (r : Reg) (hr6 : r ≠ .x6) (hr8 : r ≠ .x8) (hr9 : r ≠ .x9) : s6.getReg r = s.getReg r := by
    rw [getReg_exec_SD, getReg_exec_SD, getReg_exec_SD, getReg_exec_SRAI _ _ _ _ _ hr9,
      getReg_exec_LD _ _ _ _ _ hr8, getReg_exec_LD _ _ _ _ _ hr6]
  refine ⟨s7, (((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6, pc7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x5 (by decide) (by decide) (by decide), hx5]
  · dsimp only [s7, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide),
      hreg_step .x10 (by decide) (by decide) (by decide), hreg_step .x7 (by decide) (by decide) (by decide),
      hsrc, hstr, word, BitVec.ofNat_add]
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x11 (by decide) (by decide) (by decide), hdst]
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x7 (by decide) (by decide) (by decide), hstr]
  · rw [hm_s7, hm_s6, if_neg hne02, hm_s5, if_neg hne01, hm_s4, if_pos rfl]
  · rw [hm_s7, hm_s6, if_neg hne12, hm_s5, if_pos rfl]
  · rw [hm_s7, hm_s6, if_pos rfl]
  · intro a hne0 hne1 hne2
    rw [hm_s7, hm_s6, if_neg hne2, hm_s5, if_neg hne1, hm_s4, if_neg hne0]

private theorem run_copy1_chunk {p k : Nat} (baseIdx startI dstOff : Nat)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 188)
    (hbase_hi : baseIdx + 6 * 85 < 2 ^ 40)
    (hdo_mod : dstOff % 8 = 0)
    (hstart_do : dstOff = 24 * startI)
    {N : Nat} (hN85 : N ≤ 85) (hNn : startI + N ≤ 255)
    (hget : ∀ j r, j < N → r < 6 → image.code[baseIdx + 6 * j + r]? = (step1Code j)[r]?)
    {s0 : State}
    (hpc0 : s0.pc = word (4096 + 4 * baseIdx))
    (hx5  : s0.getReg .x5  = 1#64)
    (hx10 : s0.getReg .x10 = word (DIMENSION_INPUT_BASE + startI * (8 * k)))
    (hx11 : s0.getReg .x11 = word (riscvDimensionOutputBase p k + dstOff))
    (hx7  : s0.getReg .x7  = word (8 * k)) :
    ∀ m : Nat, m ≤ N →
      ∃ s' : State,
        GuardedRuns (dimensionRegions p k image 8546880 1267650600228229401496703205376 1) image s0 s' (6 * m) (6 * m) ∧
        s'.pc = word (4096 + 4 * (baseIdx + 6 * m)) ∧
        s'.getReg .x5  = 1#64 ∧
        s'.getReg .x10 = word (DIMENSION_INPUT_BASE + (startI + m) * (8 * k)) ∧
        s'.getReg .x11 = word (riscvDimensionOutputBase p k + dstOff) ∧
        s'.getReg .x7  = word (8 * k) ∧
        (∀ j, j < m → startI + j < k →
          s'.getMem (word (riscvDimensionOutputBase p k + dstOff + 24 * j)) =
            s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (8 * k) + 8)) ∧
          s'.getMem (word (riscvDimensionOutputBase p k + dstOff + 24 * j + 8)) =
            BitVec.sshiftRight (s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (8 * k) + 8))) 63 ∧
          s'.getMem (word (riscvDimensionOutputBase p k + dstOff + 24 * j + 16)) =
            BitVec.sshiftRight (s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (8 * k) + 8))) 63) ∧
        (∀ a : Word, (∀ j, j < m →
            a ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * j) ∧
            a ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * j + 8) ∧
            a ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * j + 16)) →
          s'.getMem a = s0.getMem a) := by
  intro m hm
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 65536 + 3 * 256) < 2 ^ 64 := by decide
  induction m with
  | zero =>
    refine ⟨s0, GuardedRuns.zero _ _ _, by simpa using hpc0, hx5, by simpa using hx10, hx11, hx7,
      fun _ hj _ => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h5m, h10m, h11m, h7m, hcopy, hpres⟩ := ih (by omega)
    have hmN : m < N := by omega
    have hm85 : m < 85 := by omega
    have hdec0 : (image.code[baseIdx + 6 * m]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
      rw [show baseIdx + 6 * m = baseIdx + 6 * m + 0 by omega, hget m 0 hmN (by omega)]; rfl
    have hdec1 : (image.code[baseIdx + 6 * m + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) := by
      rw [hget m 1 hmN (by omega)]; rfl
    have hdec2 : (image.code[baseIdx + 6 * m + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (24 * m)))) := by
      rw [hget m 2 hmN (by omega)]; exact decode_sdX6_24 m hm85
    have hdec3 : (image.code[baseIdx + 6 * m + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (24 * m + 8)))) := by
      rw [hget m 3 hmN (by omega)]; exact decode_sdX8_24_8 m hm85
    have hdec4 : (image.code[baseIdx + 6 * m + 4]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (24 * m + 16)))) := by
      rw [hget m 4 hmN (by omega)]; exact decode_sdX8_24_16 m hm85
    have hdec5 : (image.code[baseIdx + 6 * m + 5]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
      rw [hget m 5 hmN (by omega)]; rfl
    obtain ⟨hs8, hd0, hd1, hd2, hvs, hv0, hv1, hv2, hps, hp0, hp1', hp2'⟩ :=
      h_step1_perm p k (startI + m) dstOff m hk hkp hp (by omega) hm85 hdo_mod (by omega)
    have hne01 : word (riscvDimensionOutputBase p k + dstOff + 24 * m) ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * m + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne02 : word (riscvDimensionOutputBase p k + dstOff + 24 * m) ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * m + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne12 : word (riscvDimensionOutputBase p k + dstOff + 24 * m + 8) ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * m + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    obtain ⟨sm1, gstep, pcm1, h5m1, h10m1, h11m1, h7m1, hm0, hm1, hm2, hmo⟩ :=
      run_copy1_step (idx := baseIdx + 6 * m) (src := DIMENSION_INPUT_BASE + (startI + m) * (8 * k))
        (dst := riscvDimensionOutputBase p k + dstOff) (off := 24 * m) (stride := 8 * k)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hdec0 hdec1 hdec2 hdec3 hdec4 hdec5
        pcm h5m h10m h11m h7m hs8 hd0 hd1 hd2 hne01 hne02 hne12 hvs hv0 hv1 hv2 hps hp0 hp1' hp2'
    have h10_eq : DIMENSION_INPUT_BASE + (startI + m) * (8 * k) + 8 * k = DIMENSION_INPUT_BASE + (startI + (m + 1)) * (8 * k) := by ring
    have hpc_eq : baseIdx + 6 * m + 6 = baseIdx + 6 * (m + 1) := by omega
    refine ⟨sm1, by simpa only [show 6 * m + 6 = 6 * (m + 1) by omega] using gm.thenDo gstep,
      by rw [pcm1, hpc_eq], h5m1, by rw [h10m1, h10_eq], h11m1, h7m1, ?_, ?_⟩
    · intro j hj hjk
      by_cases hjm : j < m
      · have hprev := hcopy j hjm hjk
        refine ⟨?_, ?_, ?_⟩
        · rw [hmo _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]; exact hprev.1
        · rw [hmo _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]; exact hprev.2.1
        · rw [hmo _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]; exact hprev.2.2
      · have hjeq : j = m := by omega
        subst hjeq
        have hin_lt : DIMENSION_INPUT_BASE + (startI + j) * (8 * k) + 8 < riscvDimensionOutputBase p k := by
          have h1 : startI + j + 1 ≤ k := hjk
          have h2 : (startI + j + 1) * k ≤ k * k := Nat.mul_le_mul_right k h1
          have : (startI + j) * (8 * k) + 8 ≤ 8 * (k * k) := by nlinarith
          omega
        have hsrc_pres : sm.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (8 * k) + 8)) =
            s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (8 * k) + 8)) :=
          hpres _ (fun j' _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩)
        refine ⟨by rw [hm0, hsrc_pres], by rw [hm1, hsrc_pres], by rw [hm2, hsrc_pres]⟩
    · intro a ha
      have ham := ha m (by omega)
      rw [hmo a ham.1 ham.2.1 ham.2.2]
      exact hpres a (fun j' hj' => ha j' (by omega))


private theorem run_copy2_chunk {p k : Nat} (baseIdx startI dstOff : Nat)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256) (hp2 : 189 ≤ p)
    (hbase_hi : baseIdx + 7 * 85 < 2 ^ 40)
    (hdo_mod : dstOff % 8 = 0)
    (hstart_do : dstOff = 24 * startI)
    {N : Nat} (hN85 : N ≤ 85) (hNn : startI + N ≤ 255)
    (hget : ∀ j r, j < N → r < 7 → image.code[baseIdx + 7 * j + r]? = (step2Code j)[r]?)
    {s0 : State}
    (hpc0 : s0.pc = word (4096 + 4 * baseIdx))
    (hx5  : s0.getReg .x5  = 1#64)
    (hx10 : s0.getReg .x10 = word (DIMENSION_INPUT_BASE + startI * (16 * k)))
    (hx11 : s0.getReg .x11 = word (riscvDimensionOutputBase p k + dstOff))
    (hx7  : s0.getReg .x7  = word (16 * k)) :
    ∀ m : Nat, m ≤ N →
      ∃ s' : State,
        GuardedRuns (dimensionRegions p k image 8546880 1267650600228229401496703205376 1) image s0 s' (7 * m) (7 * m) ∧
        s'.pc = word (4096 + 4 * (baseIdx + 7 * m)) ∧
        s'.getReg .x5  = 1#64 ∧
        s'.getReg .x10 = word (DIMENSION_INPUT_BASE + (startI + m) * (16 * k)) ∧
        s'.getReg .x11 = word (riscvDimensionOutputBase p k + dstOff) ∧
        s'.getReg .x7  = word (16 * k) ∧
        (∀ j, j < m → startI + j < k →
          s'.getMem (word (riscvDimensionOutputBase p k + dstOff + 24 * j)) =
            s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 8)) ∧
          s'.getMem (word (riscvDimensionOutputBase p k + dstOff + 24 * j + 8)) =
            s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 16)) ∧
          s'.getMem (word (riscvDimensionOutputBase p k + dstOff + 24 * j + 16)) =
            BitVec.sshiftRight (s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 16))) 63) ∧
        (∀ a : Word, (∀ j, j < m →
            a ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * j) ∧
            a ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * j + 8) ∧
            a ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * j + 16)) →
          s'.getMem a = s0.getMem a) := by
  intro m hm
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_two hp2 hp
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 65536 + 3 * 256) < 2 ^ 64 := by decide
  induction m with
  | zero =>
    refine ⟨s0, GuardedRuns.zero _ _ _, by simpa using hpc0, hx5, by simpa using hx10, hx11, hx7,
      fun _ hj _ => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h5m, h10m, h11m, h7m, hcopy, hpres⟩ := ih (by omega)
    have hmN : m < N := by omega
    have hm85 : m < 85 := by omega
    have hdec0 : (image.code[baseIdx + 7 * m]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
      rw [show baseIdx + 7 * m = baseIdx + 7 * m + 0 by omega, hget m 0 hmN (by omega)]; rfl
    have hdec1 : (image.code[baseIdx + 7 * m + 1]?).bind decodeInstruction = some (.base (.LD .x8 .x10 16)) := by
      rw [hget m 1 hmN (by omega)]; rfl
    have hdec2 : (image.code[baseIdx + 7 * m + 2]?).bind decodeInstruction = some (.base (.SRAI .x9 .x8 63)) := by
      rw [hget m 2 hmN (by omega)]; rfl
    have hdec3 : (image.code[baseIdx + 7 * m + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (24 * m)))) := by
      rw [hget m 3 hmN (by omega)]; exact decode_sdX6_24 m hm85
    have hdec4 : (image.code[baseIdx + 7 * m + 4]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (24 * m + 8)))) := by
      rw [hget m 4 hmN (by omega)]; exact decode_sdX8_24_8 m hm85
    have hdec5 : (image.code[baseIdx + 7 * m + 5]?).bind decodeInstruction = some (.base (.SD .x11 .x9 (BitVec.ofNat 12 (24 * m + 16)))) := by
      rw [hget m 5 hmN (by omega)]; exact decode_sdX9_24_16 m hm85
    have hdec6 : (image.code[baseIdx + 7 * m + 6]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
      rw [hget m 6 hmN (by omega)]; rfl
    obtain ⟨hs8, hs16, hd0, hd1, hd2, hvs, hvs1, hv0, hv1, hv2, hps, hps1, hp0, hp1', hp2'⟩ :=
      h_step2_perm p k (startI + m) dstOff m hk hkp hp hp2 (by omega) hm85 hdo_mod (by omega)
    have hne01 : word (riscvDimensionOutputBase p k + dstOff + 24 * m) ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * m + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne02 : word (riscvDimensionOutputBase p k + dstOff + 24 * m) ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * m + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne12 : word (riscvDimensionOutputBase p k + dstOff + 24 * m + 8) ≠ word (riscvDimensionOutputBase p k + dstOff + 24 * m + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    obtain ⟨sm1, gstep, pcm1, h5m1, h10m1, h11m1, h7m1, hm0, hm1, hm2, hmo⟩ :=
      run_copy2_step (idx := baseIdx + 7 * m) (src := DIMENSION_INPUT_BASE + (startI + m) * (16 * k))
        (dst := riscvDimensionOutputBase p k + dstOff) (off := 24 * m) (stride := 16 * k)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hdec0 hdec1 hdec2 hdec3 hdec4 hdec5 hdec6
        pcm h5m h10m h11m h7m hs8 hs16 hd0 hd1 hd2 hne01 hne02 hne12 hvs hvs1 hv0 hv1 hv2 hps hps1 hp0 hp1' hp2'
    have h10_eq : DIMENSION_INPUT_BASE + (startI + m) * (16 * k) + 16 * k = DIMENSION_INPUT_BASE + (startI + (m + 1)) * (16 * k) := by ring
    have hpc_eq : baseIdx + 7 * m + 7 = baseIdx + 7 * (m + 1) := by omega
    refine ⟨sm1, by simpa only [show 7 * m + 7 = 7 * (m + 1) by omega] using gm.thenDo gstep,
      by rw [pcm1, hpc_eq], h5m1, by rw [h10m1, h10_eq], h11m1, h7m1, ?_, ?_⟩
    · intro j hj hjk
      by_cases hjm : j < m
      · have hprev := hcopy j hjm hjk
        refine ⟨?_, ?_, ?_⟩
        · rw [hmo _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]; exact hprev.1
        · rw [hmo _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]; exact hprev.2.1
        · rw [hmo _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]; exact hprev.2.2
      · have hjeq : j = m := by omega
        subst hjeq
        have hin_lt : DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 16 < riscvDimensionOutputBase p k := by
          have h1 : startI + j + 1 ≤ k := hjk
          have h2 : (startI + j + 1) * k ≤ k * k := Nat.mul_le_mul_right k h1
          have : (startI + j) * (16 * k) + 16 ≤ 8 * (k * k * 2) := by nlinarith
          omega
        have hsrc_pres : sm.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 8)) =
            s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 8)) :=
          hpres _ (fun j' _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩)
        have hsrc_pres1 : sm.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 16)) =
            s0.getMem (word (DIMENSION_INPUT_BASE + (startI + j) * (16 * k) + 16)) :=
          hpres _ (fun j' _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩)
        refine ⟨by rw [hm0, hsrc_pres], by rw [hm1, hsrc_pres1], by rw [hm2, hsrc_pres1]⟩
    · intro a ha
      have ham := ha m (by omega)
      rw [hmo a ham.1 ham.2.1 ham.2.2]
      exact hpres a (fun j' hj' => ha j' (by omega))

private theorem run_bump {regs : MemoryRegions} {s : State} {idx dst src stride : Nat}
    (hb : idx < 2 ^ 40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 2040))))
    (hpc  : s.pc = word (4096 + 4 * idx))
    (hx5  : s.getReg .x5  = 1#64)
    (hsrc : s.getReg .x10 = word src)
    (hdst : s.getReg .x11 = word dst)
    (hstr : s.getReg .x7  = word stride) :
    ∃ s' : State,
      GuardedRuns regs image s s' 1 1 ∧
      s'.pc = word (4096 + 4 * (idx + 1)) ∧
      s'.getReg .x5  = 1#64 ∧
      s'.getReg .x10 = word src ∧
      s'.getReg .x11 = word (dst + 2040) ∧
      s'.getReg .x7  = word stride ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.ADDI .x11 .x11 (BitVec.ofNat 12 2040))
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s idx (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 2040))) hb hpc hdec) rfl rfl
  have pc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step idx
  refine ⟨s1, g0, pc1, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · rw [getReg_exec_ADDI _ _ _ _ _ (by decide), hx5]
  · rw [getReg_exec_ADDI _ _ _ _ _ (by decide), hsrc]
  · dsimp only [s1, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hdst, signExtend12_ofNat_small 2040 (by omega)]
    unfold word; rw [← BitVec.ofNat_add]
  · rw [getReg_exec_ADDI _ _ _ _ _ (by decide), hstr]


private theorem run_shift2 {regs : MemoryRegions} {s : State} {idx dst src k : Nat}
    (hb : idx < 2 ^ 40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI .x7 .x7 1)))
    (hpc  : s.pc = word (4096 + 4 * idx))
    (hx5  : s.getReg .x5  = 1#64)
    (hsrc : s.getReg .x10 = word src)
    (hdst : s.getReg .x11 = word dst)
    (hstr : s.getReg .x7  = word (8 * k))
    (hkle : k ≤ 1024) :
    ∃ s' : State,
      GuardedRuns regs image s s' 1 1 ∧
      s'.pc = word (4096 + 4 * (idx + 1)) ∧
      s'.getReg .x5  = 1#64 ∧
      s'.getReg .x10 = word src ∧
      s'.getReg .x11 = word dst ∧
      s'.getReg .x7  = word (16 * k) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.SLLI .x7 .x7 1)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s idx (.base (.SLLI .x7 .x7 1)) hb hpc hdec) rfl rfl
  have pc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step idx
  refine ⟨s1, g0, pc1, ?_, ?_, ?_, ?_, fun _ => getMem_exec_SLLI _ _ _ _ _⟩
  · rw [getReg_exec_SLLI _ _ _ _ _ (by decide), hx5]
  · rw [getReg_exec_SLLI _ _ _ _ _ (by decide), hsrc]
  · rw [getReg_exec_SLLI _ _ _ _ _ (by decide), hdst]
  · have h : s1.getReg .x7 = (s.getReg .x7) <<< (1 : Nat) := by
      dsimp only [s1, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
    rw [h, hstr]; exact word_shl1 k hkle

private theorem run_tail1 {regs : MemoryRegions} {s : State} {src dst extra : Nat}
    (hpc   : s.pc = word (4096 + 4 * 1538))
    (hx5   : s.getReg .x5  = 1#64)
    (hsrc  : s.getReg .x10 = word src)
    (hdst  : s.getReg .x11 = word dst)
    (hsrc8 : word src + signExtend12 8 = word (src + 8))
    (hdst0 : word dst + signExtend12 (BitVec.ofNat 12 0) = word (dst + 0))
    (hdst1 : word dst + signExtend12 (BitVec.ofNat 12 8) = word (dst + 0 + 8))
    (hdst2 : word dst + signExtend12 (BitVec.ofNat 12 16) = word (dst + 0 + 16))
    (hne01 : word (dst + 0) ≠ word (dst + 0 + 8))
    (hne02 : word (dst + 0) ≠ word (dst + 0 + 16))
    (hne12 : word (dst + 0 + 8) ≠ word (dst + 0 + 16))
    (hvalS : accessValid (word (src + 8)) 8 = true)
    (hval0 : accessValid (word (dst + 0)) 8 = true)
    (hval1 : accessValid (word (dst + 0 + 8)) 8 = true)
    (hval2 : accessValid (word (dst + 0 + 16)) 8 = true)
    (hprmS : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprm0 : regs.permits image (word (dst + 0)).toNat 8 true = true)
    (hprm1 : regs.permits image (word (dst + 0 + 8)).toNat 8 true = true)
    (hprm2 : regs.permits image (word (dst + 0 + 16)).toNat 8 true = true) :
    let r := execute image (7 + extra) s (some regs)
    r.exit = .success ∧
    r.cycles = 7 ∧
    r.state.getMem (word (dst + 0)) = s.getMem (word (src + 8)) ∧
    r.state.getMem (word (dst + 0 + 8)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
    r.state.getMem (word (dst + 0 + 16)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
    (∀ a : Word, a ≠ word (dst + 0) → a ≠ word (dst + 0 + 8) → a ≠ word (dst + 0 + 16) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
  let s3 := execInstrBr s2 (.SD .x11 .x6 (BitVec.ofNat 12 0))
  let s4 := execInstrBr s3 (.SD .x11 .x8 (BitVec.ofNat 12 8))
  let s5 := execInstrBr s4 (.SD .x11 .x8 (BitVec.ofNat 12 16))
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have hdec0 : (image.code[1538]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
    rw [show (1538 : Nat) = 1538 + 0 by omega, get_tail1 0 (by omega)]; rfl
  have hdec1 : (image.code[1538 + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) := by
    rw [get_tail1 1 (by omega)]; rfl
  have hdec2 : (image.code[1538 + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 0))) := by
    rw [get_tail1 2 (by omega)]; rfl
  have hdec3 : (image.code[1538 + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 8))) := by
    rw [get_tail1 3 (by omega)]; rfl
  have hdec4 : (image.code[1538 + 4]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 16))) := by
    rw [get_tail1 4 (by omega)]; rfl
  have hdec5 : (image.code[1538 + 5]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
    rw [get_tail1 5 (by omega)]; rfl
  have hdec6 : (image.code[1538 + 6]?).bind decodeInstruction = some (.base .ECALL) := by
    rw [get_tail1 6 (by omega)]; rfl
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 1538 (.base (.LD .x6 .x10 8)) (by decide) hpc hdec0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * (1538 + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step 1538
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 (1538 + 1) (.base (.SRAI .x8 .x6 63)) (by decide) pc1 hdec1) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * (1538 + 2)) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step (1538 + 1)
  have hx11_2 : s2.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 (1538 + 2) (.base (.SD .x11 .x6 (BitVec.ofNat 12 0))) (by decide) pc2 hdec2)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_2, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_2, hdst0, hval0, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * (1538 + 3)) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step (1538 + 2)
  have hx11_3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_2]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 (1538 + 3) (.base (.SD .x11 .x8 (BitVec.ofNat 12 8))) (by decide) pc3 hdec3)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_3, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_3, hdst1, hval1, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * (1538 + 4)) := by change s3.pc + 4#64 = _; rw [pc3]; exact pc_step (1538 + 3)
  have hx11_4 : s4.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_3]
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 (1538 + 4) (.base (.SD .x11 .x8 (BitVec.ofNat 12 16))) (by decide) pc4 hdec4)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_4, hdst2]; exact hprm2)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_4, hdst2, hval2, ite_true, s5])
  have pc5 : s5.pc = word (4096 + 4 * (1538 + 5)) := by change s4.pc + 4#64 = _; rw [pc4]; exact pc_step (1538 + 4)
  have g5 : GuardedRuns regs image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 (1538 + 5) (.base (.ADDI .x10 .x0 0)) (by decide) pc5 hdec5) rfl rfl
  have pc6 : s6.pc = word (4096 + 4 * (1538 + 6)) := by change s5.pc + 4#64 = _; rw [pc5]; exact pc_step (1538 + 5)
  have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
    dsimp only [s1, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
  have hx6_2 : s2.getReg .x6 = s.getMem (word (src + 8)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx6_1]
  have hx8_2 : s2.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    dsimp only [s2, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx6_1]; rfl
  have hx8_3 : s3.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by rw [getReg_exec_SD, hx8_2]
  have hx8_4 : s4.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by rw [getReg_exec_SD, hx8_3]
  have hm_s3 (a : Word) : s3.getMem a = if a = word (dst + 0) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hx11_2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + 0 + 8) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
    rw [getMem_exec_SD, hx11_3, hdst1, hx8_3]
  have hm_s5 (a : Word) : s5.getMem a = if a = word (dst + 0 + 16) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s4.getMem a := by
    rw [getMem_exec_SD, hx11_4, hdst2, hx8_4]
  have hm_s6 (a : Word) : s6.getMem a = s5.getMem a := getMem_exec_ADDI _ _ _ _ _
  have hx5_6 : s6.getReg .x5 = 1#64 := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SD, getReg_exec_SD, getReg_exec_SD,
      getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx5]
  have hx10_6 : s6.getReg .x10 = 0#64 := by
    dsimp only [s6, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
  have g_all : GuardedRuns regs image s s6 6 6 := ((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5
  have hhalt := g_all.halt_success (fetch_of_code image s6 (1538 + 6) (.base .ECALL) (by decide) pc6 hdec6) hx5_6 hx10_6 extra
  dsimp only
  rw [show 7 + extra = 6 + (extra + 1) by omega, hhalt]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hm_s6, hm_s5, if_neg hne02, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
  · rw [hm_s6, hm_s5, if_neg hne12, hm_s4, if_pos rfl]
  · rw [hm_s6, hm_s5, if_pos rfl]
  · intro a hne0 hne1 hne2
    rw [hm_s6, hm_s5, if_neg hne2, hm_s4, if_neg hne1, hm_s3, if_neg hne0]


private theorem run_tail2 {regs : MemoryRegions} {s : State} {src dst : Nat}
    (hpc   : s.pc = word (4096 + 4 * 3334))
    (hx5   : s.getReg .x5  = 1#64)
    (hsrc  : s.getReg .x10 = word src)
    (hdst  : s.getReg .x11 = word dst)
    (hsrc8 : word src + signExtend12 8 = word (src + 8))
    (hsrc16 : word src + signExtend12 16 = word (src + 16))
    (hdst0 : word dst + signExtend12 (BitVec.ofNat 12 0) = word (dst + 0))
    (hdst1 : word dst + signExtend12 (BitVec.ofNat 12 8) = word (dst + 0 + 8))
    (hdst2 : word dst + signExtend12 (BitVec.ofNat 12 16) = word (dst + 0 + 16))
    (hne01 : word (dst + 0) ≠ word (dst + 0 + 8))
    (hne02 : word (dst + 0) ≠ word (dst + 0 + 16))
    (hne12 : word (dst + 0 + 8) ≠ word (dst + 0 + 16))
    (hvalS : accessValid (word (src + 8)) 8 = true)
    (hvalS1 : accessValid (word (src + 16)) 8 = true)
    (hval0 : accessValid (word (dst + 0)) 8 = true)
    (hval1 : accessValid (word (dst + 0 + 8)) 8 = true)
    (hval2 : accessValid (word (dst + 0 + 16)) 8 = true)
    (hprmS : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprmS1 : regs.permits image (word (src + 16)).toNat 8 false = true)
    (hprm0 : regs.permits image (word (dst + 0)).toNat 8 true = true)
    (hprm1 : regs.permits image (word (dst + 0 + 8)).toNat 8 true = true)
    (hprm2 : regs.permits image (word (dst + 0 + 16)).toNat 8 true = true) :
    let r := execute image 8 s (some regs)
    r.exit = .success ∧
    r.cycles = 8 ∧
    r.state.getMem (word (dst + 0)) = s.getMem (word (src + 8)) ∧
    r.state.getMem (word (dst + 0 + 8)) = s.getMem (word (src + 16)) ∧
    r.state.getMem (word (dst + 0 + 16)) = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 ∧
    (∀ a : Word, a ≠ word (dst + 0) → a ≠ word (dst + 0 + 8) → a ≠ word (dst + 0 + 16) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.SRAI .x9 .x8 63)
  let s4 := execInstrBr s3 (.SD .x11 .x6 (BitVec.ofNat 12 0))
  let s5 := execInstrBr s4 (.SD .x11 .x8 (BitVec.ofNat 12 8))
  let s6 := execInstrBr s5 (.SD .x11 .x9 (BitVec.ofNat 12 16))
  let s7 := execInstrBr s6 (.ADDI .x10 .x0 0)
  have hdec0 : (image.code[3334]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
    rw [show (3334 : Nat) = 3334 + 0 by omega, get_tail2 0 (by omega)]; rfl
  have hdec1 : (image.code[3334 + 1]?).bind decodeInstruction = some (.base (.LD .x8 .x10 16)) := by
    rw [get_tail2 1 (by omega)]; rfl
  have hdec2 : (image.code[3334 + 2]?).bind decodeInstruction = some (.base (.SRAI .x9 .x8 63)) := by
    rw [get_tail2 2 (by omega)]; rfl
  have hdec3 : (image.code[3334 + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 0))) := by
    rw [get_tail2 3 (by omega)]; rfl
  have hdec4 : (image.code[3334 + 4]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 8))) := by
    rw [get_tail2 4 (by omega)]; rfl
  have hdec5 : (image.code[3334 + 5]?).bind decodeInstruction = some (.base (.SD .x11 .x9 (BitVec.ofNat 12 16))) := by
    rw [get_tail2 5 (by omega)]; rfl
  have hdec6 : (image.code[3334 + 6]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
    rw [get_tail2 6 (by omega)]; rfl
  have hdec7 : (image.code[3334 + 7]?).bind decodeInstruction = some (.base .ECALL) := by
    rw [get_tail2 7 (by omega)]; rfl
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 3334 (.base (.LD .x6 .x10 8)) (by decide) hpc hdec0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * (3334 + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step 3334
  have hx10_1 : s1.getReg .x10 = word src := by rw [getReg_exec_LD _ _ _ _ _ (by decide), hsrc]
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 (3334 + 1) (.base (.LD .x8 .x10 16)) (by decide) pc1 hdec1)
      (by simp only [instructionMemoryAllowed, memAccess, hx10_1, hsrc16]; exact hprmS1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx10_1, hsrc16, hvalS1, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * (3334 + 2)) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step (3334 + 1)
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 (3334 + 2) (.base (.SRAI .x9 .x8 63)) (by decide) pc2 hdec2) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * (3334 + 3)) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step (3334 + 2)
  have hx11_3 : s3.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 (3334 + 3) (.base (.SD .x11 .x6 (BitVec.ofNat 12 0))) (by decide) pc3 hdec3)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_3, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_3, hdst0, hval0, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * (3334 + 4)) := by change s3.pc + 4#64 = _; rw [pc3]; exact pc_step (3334 + 3)
  have hx11_4 : s4.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_3]
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 (3334 + 4) (.base (.SD .x11 .x8 (BitVec.ofNat 12 8))) (by decide) pc4 hdec4)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_4, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_4, hdst1, hval1, ite_true, s5])
  have pc5 : s5.pc = word (4096 + 4 * (3334 + 5)) := by change s4.pc + 4#64 = _; rw [pc4]; exact pc_step (3334 + 4)
  have hx11_5 : s5.getReg .x11 = word dst := by rw [getReg_exec_SD, hx11_4]
  have g5 : GuardedRuns regs image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 (3334 + 5) (.base (.SD .x11 .x9 (BitVec.ofNat 12 16))) (by decide) pc5 hdec5)
      (by simp only [instructionMemoryAllowed, memAccess, hx11_5, hdst2]; exact hprm2)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx11_5, hdst2, hval2, ite_true, s6])
  have pc6 : s6.pc = word (4096 + 4 * (3334 + 6)) := by change s5.pc + 4#64 = _; rw [pc5]; exact pc_step (3334 + 5)
  have g6 : GuardedRuns regs image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 (3334 + 6) (.base (.ADDI .x10 .x0 0)) (by decide) pc6 hdec6) rfl rfl
  have pc7 : s7.pc = word (4096 + 4 * (3334 + 7)) := by change s6.pc + 4#64 = _; rw [pc6]; exact pc_step (3334 + 6)
  have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
    dsimp only [s1, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
  have hx6_3 : s3.getReg .x6 = s.getMem (word (src + 8)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx6_1]
  have hx8_2 : s2.getReg .x8 = s.getMem (word (src + 16)) := by
    dsimp only [s2, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx10_1, hsrc16, getMem_exec_LD]
  have hx8_3 : s3.getReg .x8 = s.getMem (word (src + 16)) := by rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx8_2]
  have hx8_4 : s4.getReg .x8 = s.getMem (word (src + 16)) := by rw [getReg_exec_SD, hx8_3]
  have hx9_3 : s3.getReg .x9 = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 := by
    dsimp only [s3, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx8_2]; rfl
  have hx9_4 : s4.getReg .x9 = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 := by rw [getReg_exec_SD, hx9_3]
  have hx9_5 : s5.getReg .x9 = BitVec.sshiftRight (s.getMem (word (src + 16))) 63 := by rw [getReg_exec_SD, hx9_4]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + 0) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hx11_3, hdst0, hx6_3, getMem_exec_SRAI, getMem_exec_LD, getMem_exec_LD]
  have hm_s5 (a : Word) : s5.getMem a = if a = word (dst + 0 + 8) then s.getMem (word (src + 16)) else s4.getMem a := by
    rw [getMem_exec_SD, hx11_4, hdst1, hx8_4]
  have hm_s6 (a : Word) : s6.getMem a = if a = word (dst + 0 + 16) then BitVec.sshiftRight (s.getMem (word (src + 16))) 63 else s5.getMem a := by
    rw [getMem_exec_SD, hx11_5, hdst2, hx9_5]
  have hm_s7 (a : Word) : s7.getMem a = s6.getMem a := getMem_exec_ADDI _ _ _ _ _
  have hx5_7 : s7.getReg .x5 = 1#64 := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SD, getReg_exec_SD, getReg_exec_SD,
      getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx5]
  have hx10_7 : s7.getReg .x10 = 0#64 := by
    dsimp only [s7, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
  have g_all : GuardedRuns regs image s s7 7 7 := (((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6
  have hhalt := g_all.halt_success (fetch_of_code image s7 (3334 + 7) (.base .ECALL) (by decide) pc7 hdec7) hx5_7 hx10_7 0
  dsimp only
  rw [hhalt]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hm_s7, hm_s6, if_neg hne02, hm_s5, if_neg hne01, hm_s4, if_pos rfl]
  · rw [hm_s7, hm_s6, if_neg hne12, hm_s5, if_pos rfl]
  · rw [hm_s7, hm_s6, if_pos rfl]
  · intro a hne0 hne1 hne2
    rw [hm_s7, hm_s6, if_neg hne2, hm_s5, if_neg hne1, hm_s4, if_neg hne0]

private theorem run_preamble {regs : MemoryRegions} {s0 : State} {dst k : Nat}
    (hkle : k ≤ 256)
    (hpc0 : s0.pc = word 4096)
    (ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1  : s0.getReg .x11 = word dst)
    (ha2  : s0.getReg .x12 = word k) :
    ∃ s3 : State,
      GuardedRuns regs image s0 s3 3 3 ∧
      s3.pc = word (4096 + 4 * 3) ∧
      s3.getReg .x5  = 1#64 ∧
      s3.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s3.getReg .x11 = word dst ∧
      s3.getReg .x7  = word (8 * k) ∧
      s3.getReg .x28 = s0.getReg .x13 + signExtend12 4095 ∧
      (∀ a : Word, s3.getMem a = s0.getMem a) := by
  let s1 := execInstrBr s0 (.SLLI .x7 .x12 3)
  let s2 := execInstrBr s1 (.ADDI .x5 .x0 1)
  let s3 := execInstrBr s2 (.ADDI .x28 .x13 4095)
  have hdec0 : (image.code[0]?).bind decodeInstruction = some (.base (.SLLI .x7 .x12 3)) := by
    rw [get_pre 0 (by omega)]; rfl
  have hdec1 : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := by
    rw [get_pre 1 (by omega)]; rfl
  have hdec2 : (image.code[2]?).bind decodeInstruction = some (.base (.ADDI .x28 .x13 4095)) := by
    rw [get_pre 2 (by omega)]; rfl
  have g0 : GuardedRuns regs image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.SLLI .x7 .x12 3)) (by decide) (by simpa using hpc0) hdec0) rfl rfl
  have pc1 : s1.pc = word (4096 + 4 * 1) := by change s0.pc + 4#64 = _; rw [hpc0]; exact pc_step 0
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x5 .x0 1)) (by decide) pc1 hdec1) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 2) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step 1
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x28 .x13 4095)) (by decide) pc2 hdec2) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 3) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step 2
  have hx5 : s3.getReg .x5 = 1#64 := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide)]
    dsimp only [s2, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
  have hx10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide), ha0]
  have hx11 : s3.getReg .x11 = word dst := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide), ha1]
  have hx7 : s3.getReg .x7 = word (8 * k) := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide)]
    have h : (execInstrBr s0 (.SLLI .x7 .x12 3)).getReg .x7 = (s0.getReg .x12) <<< (3 : Nat) := by
      dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
    rw [h, ha2]; exact word_shl3 k (by omega)
  have hx28 : s3.getReg .x28 = s0.getReg .x13 + signExtend12 4095 := by
    have h13 : s2.getReg .x13 = s0.getReg .x13 := by
      rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide)]
    dsimp only [s3, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), h13]
  have hmem (a : Word) : s3.getMem a = s0.getMem a := by
    rw [getMem_exec_ADDI, getMem_exec_ADDI, getMem_exec_SLLI]
  exact ⟨s3, (g0.thenDo g1).thenDo g2, pc3, hx5, hx10, hx11, hx7, hx28, hmem⟩

private theorem signExtend12_4095 : signExtend12 4095 = BitVec.ofInt 64 (-1) := by decide

private theorem run_dispatch1 {regs : MemoryRegions} {s3 : State} {dst k : Nat}
    (hpc : s3.pc = word (4096 + 4 * 3))
    (hx28 : s3.getReg .x28 = 0#64) :
    ∃ s4 : State,
      GuardedRuns regs image s3 s4 1 1 ∧
      s4.pc = word (4096 + 4 * 5) ∧
      (∀ r : Reg, s4.getReg r = s3.getReg r) ∧
      (∀ a : Word, s4.getMem a = s3.getMem a) := by
  let s4 := execInstrBr s3 (.BEQ .x28 .x0 8)
  have hdec : (image.code[3]?).bind decodeInstruction = some (.base (.BEQ .x28 .x0 8)) := by
    rw [get_pre 3 (by omega)]; rfl
  have g : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BEQ .x28 .x0 8)) (by decide) hpc hdec) rfl (by rfl)
  have hx0 : s3.getReg .x0 = 0#64 := rfl
  have hpc4 : s4.pc = word (4096 + 4 * 5) := by
    rw [pc_exec_BEQ_true s3 .x28 .x0 8 (by rw [hx28, hx0]), hpc]
    decide
  exact ⟨s4, g, hpc4, fun r => getReg_exec_BEQ _ _ _ _ _, fun a => getMem_exec_BEQ _ _ _ _ _⟩

private theorem run_dispatch2 {regs : MemoryRegions} {s3 : State}
    (hpc : s3.pc = word (4096 + 4 * 3))
    (hx28 : s3.getReg .x28 = 1#64) :
    ∃ s5 : State,
      GuardedRuns regs image s3 s5 2 2 ∧
      s5.pc = word (4096 + 4 * 1545) ∧
      (∀ r : Reg, s5.getReg r = s3.getReg r) ∧
      (∀ a : Word, s5.getMem a = s3.getMem a) := by
  let s4 := execInstrBr s3 (.BEQ .x28 .x0 8)
  let s5 := execInstrBr s4 (.JAL .x0 6164)
  have hdec : (image.code[3]?).bind decodeInstruction = some (.base (.BEQ .x28 .x0 8)) := by
    rw [get_pre 3 (by omega)]; rfl
  have hdec4 : (image.code[4]?).bind decodeInstruction = some (.base (.JAL .x0 6164)) := by
    rw [get_pre 4 (by omega)]; rfl
  have g : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BEQ .x28 .x0 8)) (by decide) hpc hdec) rfl (by rfl)
  have hne : (s3.getReg .x28 == s3.getReg .x0) = false := by rw [hx28]; rfl
  have hpc4 : s4.pc = word (4096 + 4 * 4) := by
    rw [pc_exec_BEQ_false s3 .x28 .x0 8 hne, hpc]; decide
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.JAL .x0 6164)) (by decide) hpc4 hdec4) rfl (by rfl)
  have hpc5 : s5.pc = word (4096 + 4 * 1545) := by
    rw [pc_exec_JAL, hpc4]; decide
  refine ⟨s5, g.thenDo g4, hpc5, ?_, ?_⟩
  · intro r; rw [show (execInstrBr s4 (.JAL .x0 6164)).getReg r = s4.getReg r from rfl, getReg_exec_BEQ]
  · intro a; rw [getMem_exec_JAL, getMem_exec_BEQ]

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 256) (basis : Basis k)
    (input : RiscvDimensionInput p basis) :
    let r := execute image 1802 (riscvDimensionInitial p image basis 8546880 1267650600228229401496703205376 1)
      (some (dimensionRegions p k image 8546880 1267650600228229401496703205376 1))
    r.exit = .success ∧
      HermiteShortVector 1267650600228229401496703205376 1 basis (riscvDimensionOutput p k 1267650600228229401496703205376 1 r.state) ∧
      r.cycles ≤ 1802 := by
  have hp_pos : 0 < p := by omega
  have ow : outputLimbs p 1267650600228229401496703205376 1 = 3 := outputLimbs_eq_three hp_pos hp
  let s0 := riscvDimensionInitial p image basis 8546880 1267650600228229401496703205376 1
  let regs := dimensionRegions p k image 8546880 1267650600228229401496703205376 1
  let dst := riscvDimensionOutputBase p k
  have hkn : k ≤ 256 := by omega
  have hkk : k * k ≤ 65536 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 2 * 65536 + 3 * 256) < 2 ^ 64 := by decide
  have hx13_init : s0.getReg .x13 = BitVec.ofNat 64 (inputLimbs p) := rfl
  obtain ⟨s3, g_pre3, pc3, hx5_3, hs3_10, hs3_11, hs3_7, hs3_28, hs3_mem⟩ :=
    run_preamble (regs := regs) (s0 := s0) (dst := dst) (k := k) hkn rfl rfl rfl rfl
  by_cases hpe : p ≤ 188
  · -- Path 1: one input limb per entry.
    have iw : inputLimbs p = 1 := inputLimbs_eq_one hp_pos hpe
    have eb : riscvDimensionEntryBits p ≤ 63 := entryBits_le_one hp_pos hpe
    have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
      dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
    have hx28_0 : s3.getReg .x28 = 0#64 := by
      rw [hs3_28, hx13_init, iw, signExtend12_4095]; decide
    obtain ⟨s2, g_disp, pc2, hregs2, hs2_mem0⟩ := run_dispatch1 (regs := regs) (s3 := s3) (dst := dst) (k := k) pc3 hx28_0
    have hx5_2 : s2.getReg .x5 = 1#64 := by rw [hregs2, hx5_3]
    have hs2_10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [hregs2, hs3_10]
    have hs2_11 : s2.getReg .x11 = word dst := by rw [hregs2, hs3_11]
    have hs2_7 : s2.getReg .x7 = word (8 * k) := by rw [hregs2, hs3_7]
    have hs2_mem : ∀ a : Word, s2.getMem a = s0.getMem a := fun a => by rw [hs2_mem0, hs3_mem]
    have hlimb (i : Fin k) :
        s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 8546880 1267650600228229401496703205376 1 i ⟨0, hk⟩ 0 (by omega)
      simp only [iw, Nat.mul_one, Nat.add_zero] at h
      have haddr : word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + 1)) := by congr 1; ring
      rw [haddr]; exact h
    obtain ⟨sa, ga, pca, h5a, h10a, h11a, h7a, hcopyA, hpresA⟩ :=
      run_copy1_chunk (baseIdx := 5) (startI := 0) (dstOff := 0) (N := 85) hk hkp hpe
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j r hj hr => by simpa using get_p1A j r hj hr)
        (by simpa using pc2) hx5_2 (by simpa using hs2_10) (by simpa using hs2_11) hs2_7 85 (le_refl _)
    obtain ⟨sb1, gb1, pcb1, h5b1, h10b1, h11b1, h7b1, hmemB1⟩ :=
      run_bump (idx := 515) (by omega) (by rw [show (515 : Nat) = 515 + 0 by omega, get_p1b1 0 (by omega)]; rfl) pca h5a h10a h11a h7a
    obtain ⟨sc, gc, pcc, h5c, h10c, h11c, h7c, hcopyB, hpresB⟩ :=
      run_copy1_chunk (baseIdx := 516) (startI := 85) (dstOff := 2040) (N := 85) hk hkp hpe
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j r hj hr => by simpa using get_p1B j r hj hr)
        (by simpa using pcb1) h5b1 (by simpa using h10b1) (by simpa [Nat.zero_add] using h11b1) h7b1 85 (le_refl _)
    obtain ⟨sb2, gb2, pcb2, h5b2, h10b2, h11b2, h7b2, hmemB2⟩ :=
      run_bump (idx := 1026) (by omega) (by rw [show (1026 : Nat) = 1026 + 0 by omega, get_p1b2 0 (by omega)]; rfl) pcc h5c h10c h11c h7c
    obtain ⟨sp, gp, pcp, h5p, h10p, h11p, h7p, hcopyC, hpresC⟩ :=
      run_copy1_chunk (baseIdx := 1027) (startI := 170) (dstOff := 4080) (N := 85) hk hkp hpe
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j r hj hr => by simpa using get_p1C j r hj hr)
        (by simpa using pcb2) h5b2 (by simpa using h10b2) (by simpa [Nat.add_assoc] using h11b2) h7b2 85 (le_refl _)
    obtain ⟨sb3, gb3, pcb3, h5b3, h10b3, h11b3, _, hmemB3⟩ :=
      run_bump (idx := 1537) (by omega) (by rw [show (1537 : Nat) = 1537 + 0 by omega, get_p1b3 0 (by omega)]; rfl) pcp h5p h10p h11p h7p
    have g_pre : GuardedRuns regs image s0 sb3 1537 1537 := by
      have h1 := (((((((g_pre3.thenDo g_disp).thenDo ga).thenDo gb1).thenDo gc).thenDo gb2).thenDo gp).thenDo gb3)
      have hs : 3 + 1 + 6 * 85 + 1 + 6 * 85 + 1 + 6 * 85 + 1 = 1537 := by omega
      rw [← hs]; exact h1
    have hin_lt_dst (i : Fin k) : DIMENSION_INPUT_BASE + i.val * (8 * k) + 8 < dst := by
      have hi1 : i.val + 1 ≤ k := i.isLt
      have hmul : (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi1
      have : i.val * (8 * k) + 8 ≤ 8 * (k * k) := by nlinarith
      have hd : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := hdst_eq
      rw [hd]
      have := ‹i.val * (8 * k) + 8 ≤ 8 * (k * k)›
      omega
    have hsb1_in (i : Fin k) : sb1.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      have hin_lt := hin_lt_dst i
      rw [hmemB1, hpresA _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hs2_mem]
      exact hlimb i
    have hsb2_in (i : Fin k) : sb2.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      have hin_lt := hin_lt_dst i
      rw [hmemB2, hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩)]
      exact hsb1_in i
    have hin_all (i : Fin k) : sp.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      have hin_lt := hin_lt_dst i
      rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩)]
      exact hsb2_in i
    have hsp_out (i : Fin k) (hi_ne : i.val ≠ 255) :
        sp.getMem (word (dst + 24 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
        sp.getMem (word (dst + 24 * i.val + 8)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 ∧
        sp.getMem (word (dst + 24 * i.val + 16)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
      by_cases hiA : i.val < 85
      · have hA := hcopyA i.val hiA (by omega); simp only [Nat.zero_add, hs2_mem] at hA
        refine ⟨?_, ?_, ?_⟩
        · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2,
              hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB1]
          exact hA.1.trans (hlimb i)
        · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2,
              hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB1]
          exact hA.2.1.trans (congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i))
        · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2,
              hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB1]
          exact hA.2.2.trans (congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i))
      · by_cases hiB : i.val < 170
        · have hj_lt : i.val - 85 < 85 := by omega
          have hB := hcopyB (i.val - 85) hj_lt (by omega)
          have h85 : 85 + (i.val - 85) = i.val := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2]
            rw [show word (dst + 24 * i.val) = word (dst + 2040 + 24 * (i.val - 85)) from congrArg word (by omega)]
            rw [hB.1, h85]; exact hsb1_in i
          · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2]
            rw [show word (dst + 24 * i.val + 8) = word (dst + 2040 + 24 * (i.val - 85) + 8) from congrArg word (by omega)]
            rw [hB.2.1, h85]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hsb1_in i)
          · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2]
            rw [show word (dst + 24 * i.val + 16) = word (dst + 2040 + 24 * (i.val - 85) + 16) from congrArg word (by omega)]
            rw [hB.2.2, h85]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hsb1_in i)
        · have hj_lt : i.val - 170 < 85 := by omega
          have hC := hcopyC (i.val - 170) hj_lt (by omega)
          have h170 : 170 + (i.val - 170) = i.val := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [show word (dst + 24 * i.val) = word (dst + 4080 + 24 * (i.val - 170)) from congrArg word (by omega)]
            rw [hC.1, h170]; exact hsb2_in i
          · rw [show word (dst + 24 * i.val + 8) = word (dst + 4080 + 24 * (i.val - 170) + 8) from congrArg word (by omega)]
            rw [hC.2.1, h170]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hsb2_in i)
          · rw [show word (dst + 24 * i.val + 16) = word (dst + 4080 + 24 * (i.val - 170) + 16) from congrArg word (by omega)]
            rw [hC.2.2, h170]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hsb2_in i)
    obtain ⟨hla, hlb0, hlb1, hlb2, hlc, hld0, hld1, hld2, hle, hlf0, hlf1, hlf2⟩ :=
      h_step1_perm p k 255 6120 0 hk hkp hpe (by omega) (by omega) (by omega) (by omega)
    have hne01 : word (dst + 6120 + 0) ≠ word (dst + 6120 + 0 + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne02 : word (dst + 6120 + 0) ≠ word (dst + 6120 + 0 + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne12 : word (dst + 6120 + 0 + 8) ≠ word (dst + 6120 + 0 + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have htail := run_tail1 (src := DIMENSION_INPUT_BASE + 255 * (8 * k)) (dst := dst + 6120) (extra := 258)
      (by simpa using pcb3) h5b3
      (by simpa [show 170 + 85 = 255 by omega] using h10b3) (by simpa [Nat.add_assoc] using h11b3)
      hla hlb0 hlb1 hlb2 hne01 hne02 hne12 hlc hld0 hld1 hld2 hle hlf0 hlf1 hlf2
    dsimp only at htail ⊢
    rw [show (1802 : Nat) = 1537 + (7 + 258) by omega, g_pre]
    obtain ⟨hexit, hcyc, hm_last0, hm_last1, hm_last2, hmo_last⟩ := htail
    simp only [Riscv.Execution.charge]
    refine ⟨hexit, ?_, by rw [hcyc]; omega⟩
    have hout : riscvDimensionOutput p k 1267650600228229401496703205376 1 (execute image (7 + 258) sb3 (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
      funext i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
      have hmem_all :
          (execute image (7 + 258) sb3 (some regs)).state.getMem (word (dst + 24 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
          (execute image (7 + 258) sb3 (some regs)).state.getMem (word (dst + 24 * i.val + 8)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 ∧
          (execute image (7 + 258) sb3 (some regs)).state.getMem (word (dst + 24 * i.val + 16)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
        by_cases hi_last : i.val = 255
        · have h0 : word (dst + 24 * i.val) = word (dst + 6120 + 0) := congrArg word (by omega)
          have h1 : word (dst + 24 * i.val + 8) = word (dst + 6120 + 0 + 8) := congrArg word (by omega)
          have h2 : word (dst + 24 * i.val + 16) = word (dst + 6120 + 0 + 16) := congrArg word (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [h0, hm_last0, hmemB3]; simpa [hi_last] using hin_all i
          · rw [h1, hm_last1, hmemB3]; simpa [hi_last] using congrArg (fun v => BitVec.sshiftRight v 63) (hin_all i)
          · rw [h2, hm_last2, hmemB3]; simpa [hi_last] using congrArg (fun v => BitVec.sshiftRight v 63) (hin_all i)
        · have hsp_i := hsp_out i hi_last
          refine ⟨?_, ?_, ?_⟩
          · rw [hmo_last _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]
            rw [hmemB3]; exact hsp_i.1
          · rw [hmo_last _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]
            rw [hmemB3]; exact hsp_i.2.1
          · rw [hmo_last _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]
            rw [hmemB3]; exact hsp_i.2.2
      have ha0_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3)) = word (dst + 24 * i.val) :=
        congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 3) = riscvDimensionOutputBase p k + 24 * i.val; ring)
      have ha1_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3 + 1)) = word (dst + 24 * i.val + 8) :=
        congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 3 + 1) = riscvDimensionOutputBase p k + 24 * i.val + 8; ring)
      have ha2_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3 + 2)) = word (dst + 24 * i.val + 16) :=
        congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 3 + 2) = riscvDimensionOutputBase p k + 24 * i.val + 16; ring)
      rw [ha0_eq, ha1_eq, ha2_eq, hmem_all.1, hmem_all.2.1, hmem_all.2.2, decodeSigned_three_sext]
      have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
      have habs : |basis i ⟨0, hk⟩| < (2 : Int) ^ 63 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hfit
      have hb := abs_lt.mp habs
      exact BitVec.toInt_ofInt_eq_self (by omega) (by have := hb.1; norm_num at this ⊢; omega) (by have := hb.2; norm_num at this ⊢; omega)
    rw [hout]
    exact short_col0_tight hk hkp hp basis input

  · -- Path 2: two input limbs per entry.
    have hp2 : 189 ≤ p := by omega
    have iw : inputLimbs p = 2 := inputLimbs_eq_two hp2 hp
    have eb : riscvDimensionEntryBits p ≤ 80 := entryBits_le_two hp
    have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) := by
      dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]
    have hx28_1 : s3.getReg .x28 = 1#64 := by
      rw [hs3_28, hx13_init, iw, signExtend12_4095]; decide
    obtain ⟨s5, g_disp, pc5, hregs5, hs5_mem0⟩ := run_dispatch2 (regs := regs) (s3 := s3) pc3 hx28_1
    have hx5_5 : s5.getReg .x5 = 1#64 := by rw [hregs5, hx5_3]
    have hs5_10 : s5.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [hregs5, hs3_10]
    have hs5_11 : s5.getReg .x11 = word dst := by rw [hregs5, hs3_11]
    have hs5_7 : s5.getReg .x7 = word (8 * k) := by rw [hregs5, hs3_7]
    obtain ⟨s2, g_shift, pc2, hx5_2, hs2_10, hs2_11, hs2_7, hs2_mem1⟩ :=
      run_shift2 (regs := regs) (s := s5) (idx := 1545) (dst := dst) (src := DIMENSION_INPUT_BASE) (k := k)
        (by omega) (by rw [show (1545 : Nat) = 1545 + 0 by omega, get_shift2 0 (by omega)]; rfl) pc5 hx5_5 hs5_10 hs5_11 hs5_7 (by omega)
    have hs2_mem : ∀ a : Word, s2.getMem a = s0.getMem a := fun a => by rw [hs2_mem1, hs5_mem0, hs3_mem]
    have hlimb0 (i : Fin k) :
        s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 8546880 1267650600228229401496703205376 1 i ⟨0, hk⟩ 0 (by omega)
      simp only [iw, Nat.add_zero] at h
      have haddr : word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * ((k * i.val) * 2 + 1)) := by congr 1; ring
      rw [haddr]; exact h
    have hlimb1 (i : Fin k) :
        s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 16)) = signedLimb (basis i ⟨0, hk⟩) 1 := by
      have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 8546880 1267650600228229401496703205376 1 i ⟨0, hk⟩ 1 (by omega)
      simp only [iw] at h
      have haddr : word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * ((k * i.val) * 2 + 1 + 1)) := by congr 1; ring
      rw [haddr]; exact h
    obtain ⟨sa, ga, pca, h5a, h10a, h11a, h7a, hcopyA, hpresA⟩ :=
      run_copy2_chunk (baseIdx := 1546) (startI := 0) (dstOff := 0) (N := 85) hk hkp hp hp2
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j r hj hr => by simpa using get_p2A j r hj hr)
        (by simpa using pc2) hx5_2 (by simpa using hs2_10) (by simpa using hs2_11) hs2_7 85 (le_refl _)
    obtain ⟨sb1, gb1, pcb1, h5b1, h10b1, h11b1, h7b1, hmemB1⟩ :=
      run_bump (idx := 2141) (by omega) (by rw [show (2141 : Nat) = 2141 + 0 by omega, get_p2b1 0 (by omega)]; rfl) pca h5a h10a h11a h7a
    obtain ⟨sc, gc, pcc, h5c, h10c, h11c, h7c, hcopyB, hpresB⟩ :=
      run_copy2_chunk (baseIdx := 2142) (startI := 85) (dstOff := 2040) (N := 85) hk hkp hp hp2
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j r hj hr => by simpa using get_p2B j r hj hr)
        (by simpa using pcb1) h5b1 (by simpa using h10b1) (by simpa [Nat.zero_add] using h11b1) h7b1 85 (le_refl _)
    obtain ⟨sb2, gb2, pcb2, h5b2, h10b2, h11b2, h7b2, hmemB2⟩ :=
      run_bump (idx := 2737) (by omega) (by rw [show (2737 : Nat) = 2737 + 0 by omega, get_p2b2 0 (by omega)]; rfl) pcc h5c h10c h11c h7c
    obtain ⟨sp, gp, pcp, h5p, h10p, h11p, h7p, hcopyC, hpresC⟩ :=
      run_copy2_chunk (baseIdx := 2738) (startI := 170) (dstOff := 4080) (N := 85) hk hkp hp hp2
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j r hj hr => by simpa using get_p2C j r hj hr)
        (by simpa using pcb2) h5b2 (by simpa using h10b2) (by simpa [Nat.add_assoc] using h11b2) h7b2 85 (le_refl _)
    obtain ⟨sb3, gb3, pcb3, h5b3, h10b3, h11b3, _, hmemB3⟩ :=
      run_bump (idx := 3333) (by omega) (by rw [show (3333 : Nat) = 3333 + 0 by omega, get_p2b3 0 (by omega)]; rfl) pcp h5p h10p h11p h7p
    have g_pre : GuardedRuns regs image s0 sb3 1794 1794 := by
      have h1 := (((((((g_pre3.thenDo g_disp).thenDo g_shift).thenDo ga).thenDo gb1).thenDo gc).thenDo gb2).thenDo gp).thenDo gb3
      have hs : 3 + 2 + 1 + 7 * 85 + 1 + 7 * 85 + 1 + 7 * 85 + 1 = 1794 := by decide
      rw [← hs]; exact h1
    have hin_lt_dst (i : Fin k) : DIMENSION_INPUT_BASE + i.val * (16 * k) + 16 < dst := by
      have hi1 : i.val + 1 ≤ k := i.isLt
      have hmul : (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi1
      have : i.val * (16 * k) + 16 ≤ 8 * (k * k * 2) := by nlinarith
      have hd : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k * 2) := hdst_eq
      rw [hd]
      omega
    have hpres3 (st st' : State) (h : ∀ a : Word, (∀ j, j < 85 →
        a ≠ word (dst + 0 + 24 * j) ∧ a ≠ word (dst + 0 + 24 * j + 8) ∧ a ≠ word (dst + 0 + 24 * j + 16)) → st'.getMem a = st.getMem a)
        (i : Fin k) (d : Nat) : True := trivial
    have hsb1_in (i : Fin k) :
        sb1.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
        sb1.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 16)) = signedLimb (basis i ⟨0, hk⟩) 1 := by
      have hin_lt := hin_lt_dst i
      have hp0 := hpresA _ (fun j _ => ⟨word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega)⟩)
      have hp1 := hpresA _ (fun j _ => ⟨word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega)⟩)
      exact ⟨by rw [hmemB1, hp0, hs2_mem]; exact hlimb0 i, by rw [hmemB1, hp1, hs2_mem]; exact hlimb1 i⟩
    have hsb2_in (i : Fin k) :
        sb2.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
        sb2.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 16)) = signedLimb (basis i ⟨0, hk⟩) 1 := by
      have hin_lt := hin_lt_dst i
      exact ⟨by rw [hmemB2, hpresB _ (fun j _ => ⟨word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega)⟩)]; exact (hsb1_in i).1,
             by rw [hmemB2, hpresB _ (fun j _ => ⟨word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega)⟩)]; exact (hsb1_in i).2⟩
    have hin_all (i : Fin k) :
        sp.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
        sp.getMem (word (DIMENSION_INPUT_BASE + i.val * (16 * k) + 16)) = signedLimb (basis i ⟨0, hk⟩) 1 := by
      have hin_lt := hin_lt_dst i
      exact ⟨by rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 8) (by omega) (by omega) (by omega)⟩)]; exact (hsb2_in i).1,
             by rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega), word_ne_of_lt (a := DIMENSION_INPUT_BASE + i.val * (16 * k) + 16) (by omega) (by omega) (by omega)⟩)]; exact (hsb2_in i).2⟩
    have hsp_out (i : Fin k) (hi_ne : i.val ≠ 255) :
        sp.getMem (word (dst + 24 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
        sp.getMem (word (dst + 24 * i.val + 8)) = signedLimb (basis i ⟨0, hk⟩) 1 ∧
        sp.getMem (word (dst + 24 * i.val + 16)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 1) 63 := by
      by_cases hiA : i.val < 85
      · have hA := hcopyA i.val hiA (by omega); simp only [Nat.zero_add, hs2_mem] at hA
        have hin_lt := hin_lt_dst i
        refine ⟨?_, ?_, ?_⟩
        · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2,
              hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB1]
          exact hA.1.trans (hlimb0 i)
        · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2,
              hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB1]
          exact hA.2.1.trans (hlimb1 i)
        · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2,
              hpresB _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB1]
          exact hA.2.2.trans (congrArg (fun v => BitVec.sshiftRight v 63) (hlimb1 i))
      · by_cases hiB : i.val < 170
        · have hj_lt : i.val - 85 < 85 := by omega
          have hB := hcopyB (i.val - 85) hj_lt (by omega)
          have h85 : 85 + (i.val - 85) = i.val := by omega
          have hin_lt := hin_lt_dst i
          refine ⟨?_, ?_, ?_⟩
          · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2]
            rw [show word (dst + 24 * i.val) = word (dst + 2040 + 24 * (i.val - 85)) from congrArg word (by omega)]
            rw [hB.1, h85]; exact (hsb1_in i).1
          · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2]
            rw [show word (dst + 24 * i.val + 8) = word (dst + 2040 + 24 * (i.val - 85) + 8) from congrArg word (by omega)]
            rw [hB.2.1, h85]; exact (hsb1_in i).2
          · rw [hpresC _ (fun j _ => ⟨word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega), word_ne_of_lt (by omega) (by omega) (by omega)⟩), hmemB2]
            rw [show word (dst + 24 * i.val + 16) = word (dst + 2040 + 24 * (i.val - 85) + 16) from congrArg word (by omega)]
            rw [hB.2.2, h85]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hsb1_in i).2
        · have hj_lt : i.val - 170 < 85 := by omega
          have hC := hcopyC (i.val - 170) hj_lt (by omega)
          have h170 : 170 + (i.val - 170) = i.val := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [show word (dst + 24 * i.val) = word (dst + 4080 + 24 * (i.val - 170)) from congrArg word (by omega)]
            rw [hC.1, h170]; exact (hsb2_in i).1
          · rw [show word (dst + 24 * i.val + 8) = word (dst + 4080 + 24 * (i.val - 170) + 8) from congrArg word (by omega)]
            rw [hC.2.1, h170]; exact (hsb2_in i).2
          · rw [show word (dst + 24 * i.val + 16) = word (dst + 4080 + 24 * (i.val - 170) + 16) from congrArg word (by omega)]
            rw [hC.2.2, h170]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hsb2_in i).2
    obtain ⟨hla, hla1, hlb0, hlb1, hlb2, hlc, hlc1, hld0, hld1, hld2, hle, hle1, hlf0, hlf1, hlf2⟩ :=
      h_step2_perm p k 255 6120 0 hk hkp hp hp2 (by omega) (by omega) (by omega) (by omega)
    have hne01 : word (dst + 6120 + 0) ≠ word (dst + 6120 + 0 + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne02 : word (dst + 6120 + 0) ≠ word (dst + 6120 + 0 + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have hne12 : word (dst + 6120 + 0 + 8) ≠ word (dst + 6120 + 0 + 16) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have htail := run_tail2 (src := DIMENSION_INPUT_BASE + 255 * (16 * k)) (dst := dst + 6120)
      (by simpa using pcb3) h5b3
      (by simpa [show 170 + 85 = 255 by omega] using h10b3) (by simpa [Nat.add_assoc] using h11b3)
      hla hla1 hlb0 hlb1 hlb2 hne01 hne02 hne12 hlc hlc1 hld0 hld1 hld2 hle hle1 hlf0 hlf1 hlf2
    dsimp only at htail ⊢
    rw [show (1802 : Nat) = 1794 + 8 by omega, g_pre]
    obtain ⟨hexit, hcyc, hm_last0, hm_last1, hm_last2, hmo_last⟩ := htail
    simp only [Riscv.Execution.charge]
    refine ⟨hexit, ?_, by rw [hcyc]⟩
    have hout : riscvDimensionOutput p k 1267650600228229401496703205376 1 (execute image 8 sb3 (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
      funext i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
      have hmem_all :
          (execute image 8 sb3 (some regs)).state.getMem (word (dst + 24 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 ∧
          (execute image 8 sb3 (some regs)).state.getMem (word (dst + 24 * i.val + 8)) = signedLimb (basis i ⟨0, hk⟩) 1 ∧
          (execute image 8 sb3 (some regs)).state.getMem (word (dst + 24 * i.val + 16)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 1) 63 := by
        by_cases hi_last : i.val = 255
        · have h0 : word (dst + 24 * i.val) = word (dst + 6120 + 0) := congrArg word (by omega)
          have h1 : word (dst + 24 * i.val + 8) = word (dst + 6120 + 0 + 8) := congrArg word (by omega)
          have h2 : word (dst + 24 * i.val + 16) = word (dst + 6120 + 0 + 16) := congrArg word (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [h0, hm_last0, hmemB3]; simpa [hi_last] using (hin_all i).1
          · rw [h1, hm_last1, hmemB3]; simpa [hi_last] using (hin_all i).2
          · rw [h2, hm_last2, hmemB3]; simpa [hi_last] using congrArg (fun v => BitVec.sshiftRight v 63) (hin_all i).2
        · have hsp_i := hsp_out i hi_last
          refine ⟨?_, ?_, ?_⟩
          · rw [hmo_last _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]
            rw [hmemB3]; exact hsp_i.1
          · rw [hmo_last _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]
            rw [hmemB3]; exact hsp_i.2.1
          · rw [hmo_last _ (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega)) (word_ne_of_lt (by omega) (by omega) (by omega))]
            rw [hmemB3]; exact hsp_i.2.2
      have ha0_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3)) = word (dst + 24 * i.val) :=
        congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 3) = riscvDimensionOutputBase p k + 24 * i.val; ring)
      have ha1_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3 + 1)) = word (dst + 24 * i.val + 8) :=
        congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 3 + 1) = riscvDimensionOutputBase p k + 24 * i.val + 8; ring)
      have ha2_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3 + 2)) = word (dst + 24 * i.val + 16) :=
        congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 3 + 2) = riscvDimensionOutputBase p k + 24 * i.val + 16; ring)
      rw [ha0_eq, ha1_eq, ha2_eq, hmem_all.1, hmem_all.2.1, hmem_all.2.2, decodeSigned_three_two]
      have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
      have habs : |basis i ⟨0, hk⟩| < (2 : Int) ^ 80 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hfit
      have hb := abs_lt.mp habs
      have hrt := decodeSigned_signedLimb (limbs := 2) (by decide) (basis i ⟨0, hk⟩)
        (by have := hb.1; norm_num at this ⊢; omega) (by have := hb.2; norm_num at this ⊢; omega)
      simp only [decodeSigned] at hrt
      exact hrt
    rw [hout]
    exact short_col0_tight hk hkp hp basis input

end HermiteSVP.Unrolled256
