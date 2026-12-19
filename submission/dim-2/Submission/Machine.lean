import Submission.Input
import Submission.Existence

namespace HermiteSVP.Enum27

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-! ## 27-instruction modular-wrap exhaustive RV64IM SVP image (`S = 3424`) -/

def image : Image := {
  code := [
    BitVec.ofNat 32 8729603,     -- 0  (0x1000): ld x8, 8(x10)
    BitVec.ofNat 32 17118339,    -- 1  (0x1004): ld x9, 16(x10)
    BitVec.ofNat 32 25508099,    -- 2  (0x1008): ld x18, 24(x10)
    BitVec.ofNat 32 33896835,    -- 3  (0x100c): ld x19, 32(x10)
    BitVec.ofNat 32 33903379,    -- 4  (0x1010): srli x6, x10, 32
    BitVec.ofNat 32 1084576411,  -- 5  (0x1014): sraiw x5, x10, 10
    BitVec.ofNat 32 42140595,    -- 6  (0x1018): mul x7, x6, x8
    BitVec.ofNat 32 43159091,    -- 7  (0x101c): mul x28, x5, x9
    BitVec.ofNat 32 29593267,    -- 8  (0x1020): add x29, x7, x28
    BitVec.ofNat 32 951195,      -- 9  (0x1024): addiw x7, x29, 0
    BitVec.ofNat 32 64199779,    -- 10 (0x1028): bne x7, x29, +56 (-> 0x1060)
    BitVec.ofNat 32 52626355,    -- 11 (0x102c): mul x7, x6, x18
    BitVec.ofNat 32 53644851,    -- 12 (0x1030): mul x28, x5, x19
    BitVec.ofNat 32 29593395,    -- 13 (0x1034): add x30, x7, x28
    BitVec.ofNat 32 983963,      -- 14 (0x1038): addiw x7, x30, 0
    BitVec.ofNat 32 65245795,    -- 15 (0x103c): bne x7, x30, +36 (-> 0x1060)
    BitVec.ofNat 32 64914355,    -- 16 (0x1040): mul x7, x29, x29
    BitVec.ofNat 32 65998387,    -- 17 (0x1044): mul x28, x30, x30
    BitVec.ofNat 32 29593523,    -- 18 (0x1048): add x31, x7, x28
    BitVec.ofNat 32 1106251699,  -- 19 (0x104c): sub x31, x0, x31
    BitVec.ofNat 32 33192035,    -- 20 (0x1050): bgeu x20, x31, +16 (-> 0x1060)
    BitVec.ofNat 32 1018387,     -- 21 (0x1054): addi x20, x31, 0
    BitVec.ofNat 32 30781475,    -- 22 (0x1058): sd x29, 0(x11)
    BitVec.ofNat 32 31831075,    -- 23 (0x105c): sd x30, 8(x11)
    BitVec.ofNat 32 2322924819,  -- 24 (0x1060): addi x10, x10, -1881
    BitVec.ofNat 32 4194637539,  -- 25 (0x1064): bne x10, x0, -84 (-> 0x1010)
    BitVec.ofNat 32 115          -- 26 (0x1068): ecall
  ],
  data := []
}

/-! ## Fast opaque state-transition lemmas -/

private theorem getReg_setPC (s : State) (pc : BitVec 64) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := rfl

private theorem getReg_setReg_eq (s : State) (r : Reg) (v : BitVec 64) (hr : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r <;> simp_all [MachineState.setReg, MachineState.getReg]

private theorem getReg_setReg_ne (s : State) (r1 r2 : Reg) (v : BitVec 64) (h : r2 ≠ r1) :
    (s.setReg r1 v).getReg r2 = s.getReg r2 := by
  cases r1 <;> cases r2 <;> simp_all [MachineState.setReg, MachineState.getReg]

private theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl

private theorem getMem_setPC (s : State) (pc a : BitVec 64) :
    (s.setPC pc).getMem a = s.getMem a := rfl

private theorem getMem_setReg (s : State) (r : Reg) (v a : BitVec 64) :
    (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl

private theorem getMem_setMem_eq (s : State) (a v : BitVec 64) :
    (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

private theorem getMem_setMem_ne (s : State) (a b v : BitVec 64) (h : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, h]

private theorem pc_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).pc = pc := rfl

private theorem pc_setReg (s : State) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).pc = s.pc := by cases r <;> rfl

private theorem pc_setMem (s : State) (a v : BitVec 64) :
    (s.setMem a v).pc = s.pc := rfl

private theorem getReg_setMem (s : State) (a v : BitVec 64) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

private theorem exec_bne_true (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : s.getReg rs1 ≠ s.getReg rs2) :
    execInstrBr s (.BNE rs1 rs2 off) = s.setPC (s.pc + signExtend13 off) := by
  simp [execInstrBr, h]

private theorem exec_bne_false (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : s.getReg rs1 = s.getReg rs2) :
    execInstrBr s (.BNE rs1 rs2 off) = s.setPC (s.pc + 4) := by
  simp [execInstrBr, h]

private theorem exec_bgeu_true (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat) :
    execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (s.pc + signExtend13 off) := by
  have hult : (s.getReg rs1).ult (s.getReg rs2) = false := by
    simp [BitVec.ult, Nat.not_lt.mpr h]
  simp [execInstrBr, hult]

private theorem exec_bgeu_false (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : (s.getReg rs1).toNat < (s.getReg rs2).toNat) :
    execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (s.pc + 4) := by
  have hult : (s.getReg rs1).ult (s.getReg rs2) = true := by
    simp [BitVec.ult, h]
  simp [execInstrBr, hult]

/-! ## Fetch lemmas -/

private theorem fetch_of_code (s : State) (idx : Nat) (instr : Instruction)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hidx : idx < 27)
    (hdec : (image.code[idx]?.bind decodeInstruction) = some instr) :
    fetch image s = some instr := by
  unfold fetch
  rw [hpc]
  have hlt : 0x1000 + 4 * idx < 2 ^ 64 := by omega
  have hpcNat : (BitVec.ofNat 64 (0x1000 + 4 * idx)).toNat = 0x1000 + 4 * idx :=
    Nat.mod_eq_of_lt hlt
  rw [hpcNat]
  have hge : 0x1000 ≤ 0x1000 + 4 * idx := by omega
  have halign : (0x1000 + 4 * idx) % 4 = 0 := by omega
  have hdiv : (0x1000 + 4 * idx - 0x1000) / 4 = idx := by omega
  simp only [hge, halign, hdiv, and_self, ite_true]
  cases hget : image.code[idx]? with
  | none => simp [hget] at hdec
  | some w => simp [hget] at hdec ⊢; exact hdec

private theorem fetch_0 (s : State) (h : s.pc = 0x1000#64) :
    fetch image s = some (.base (.LD .x8 .x10 8#12)) := fetch_of_code s 0 _ h (by decide) rfl
private theorem fetch_1 (s : State) (h : s.pc = 0x1004#64) :
    fetch image s = some (.base (.LD .x9 .x10 16#12)) := fetch_of_code s 1 _ h (by decide) rfl
private theorem fetch_2 (s : State) (h : s.pc = 0x1008#64) :
    fetch image s = some (.base (.LD .x18 .x10 24#12)) := fetch_of_code s 2 _ h (by decide) rfl
private theorem fetch_3 (s : State) (h : s.pc = 0x100c#64) :
    fetch image s = some (.base (.LD .x19 .x10 32#12)) := fetch_of_code s 3 _ h (by decide) rfl
private theorem fetch_4 (s : State) (h : s.pc = 0x1010#64) :
    fetch image s = some (.base (.SRLI .x6 .x10 32#6)) := fetch_of_code s 4 _ h (by decide) rfl
private theorem fetch_5 (s : State) (h : s.pc = 0x1014#64) :
    fetch image s = some (.sraiw .x5 .x10 10#5) := fetch_of_code s 5 _ h (by decide) rfl
private theorem fetch_6 (s : State) (h : s.pc = 0x1018#64) :
    fetch image s = some (.base (.MUL .x7 .x6 .x8)) := fetch_of_code s 6 _ h (by decide) rfl
private theorem fetch_7 (s : State) (h : s.pc = 0x101c#64) :
    fetch image s = some (.base (.MUL .x28 .x5 .x9)) := fetch_of_code s 7 _ h (by decide) rfl
private theorem fetch_8 (s : State) (h : s.pc = 0x1020#64) :
    fetch image s = some (.base (.ADD .x29 .x7 .x28)) := fetch_of_code s 8 _ h (by decide) rfl
private theorem fetch_9 (s : State) (h : s.pc = 0x1024#64) :
    fetch image s = some (.base (.ADDIW .x7 .x29 0#12)) := fetch_of_code s 9 _ h (by decide) rfl
private theorem fetch_10 (s : State) (h : s.pc = 0x1028#64) :
    fetch image s = some (.base (.BNE .x7 .x29 (BitVec.ofInt 13 56))) := fetch_of_code s 10 _ h (by decide) rfl
private theorem fetch_11 (s : State) (h : s.pc = 0x102c#64) :
    fetch image s = some (.base (.MUL .x7 .x6 .x18)) := fetch_of_code s 11 _ h (by decide) rfl
private theorem fetch_12 (s : State) (h : s.pc = 0x1030#64) :
    fetch image s = some (.base (.MUL .x28 .x5 .x19)) := fetch_of_code s 12 _ h (by decide) rfl
private theorem fetch_13 (s : State) (h : s.pc = 0x1034#64) :
    fetch image s = some (.base (.ADD .x30 .x7 .x28)) := fetch_of_code s 13 _ h (by decide) rfl
private theorem fetch_14 (s : State) (h : s.pc = 0x1038#64) :
    fetch image s = some (.base (.ADDIW .x7 .x30 0#12)) := fetch_of_code s 14 _ h (by decide) rfl
private theorem fetch_15 (s : State) (h : s.pc = 0x103c#64) :
    fetch image s = some (.base (.BNE .x7 .x30 (BitVec.ofInt 13 36))) := fetch_of_code s 15 _ h (by decide) rfl
private theorem fetch_16 (s : State) (h : s.pc = 0x1040#64) :
    fetch image s = some (.base (.MUL .x7 .x29 .x29)) := fetch_of_code s 16 _ h (by decide) rfl
private theorem fetch_17 (s : State) (h : s.pc = 0x1044#64) :
    fetch image s = some (.base (.MUL .x28 .x30 .x30)) := fetch_of_code s 17 _ h (by decide) rfl
private theorem fetch_18 (s : State) (h : s.pc = 0x1048#64) :
    fetch image s = some (.base (.ADD .x31 .x7 .x28)) := fetch_of_code s 18 _ h (by decide) rfl
private theorem fetch_19 (s : State) (h : s.pc = 0x104c#64) :
    fetch image s = some (.base (.SUB .x31 .x0 .x31)) := fetch_of_code s 19 _ h (by decide) rfl
private theorem fetch_20 (s : State) (h : s.pc = 0x1050#64) :
    fetch image s = some (.base (.BGEU .x20 .x31 (BitVec.ofInt 13 16))) := fetch_of_code s 20 _ h (by decide) rfl
private theorem fetch_21 (s : State) (h : s.pc = 0x1054#64) :
    fetch image s = some (.base (.ADDI .x20 .x31 0#12)) := fetch_of_code s 21 _ h (by decide) rfl
private theorem fetch_22 (s : State) (h : s.pc = 0x1058#64) :
    fetch image s = some (.base (.SD .x11 .x29 0#12)) := fetch_of_code s 22 _ h (by decide) rfl
private theorem fetch_23 (s : State) (h : s.pc = 0x105c#64) :
    fetch image s = some (.base (.SD .x11 .x30 8#12)) := fetch_of_code s 23 _ h (by decide) rfl
private theorem fetch_24 (s : State) (h : s.pc = 0x1060#64) :
    fetch image s = some (.base (.ADDI .x10 .x10 (BitVec.ofInt 12 (-1881)))) := fetch_of_code s 24 _ h (by decide) rfl
private theorem fetch_25 (s : State) (h : s.pc = 0x1064#64) :
    fetch image s = some (.base (.BNE .x10 .x0 (BitVec.ofInt 13 (-84)))) := fetch_of_code s 25 _ h (by decide) rfl
private theorem fetch_26 (s : State) (h : s.pc = 0x1068#64) :
    fetch image s = some (.base .ECALL) := fetch_of_code s 26 _ h (by decide) rfl

/-! ## Modular wrap counter `iterA0` (step `-1881`, `numIters = 39227525940903936`) -/

def iterA0 (t : Nat) : BitVec 64 :=
  BitVec.ofNat 64 DIMENSION_INPUT_BASE - BitVec.ofNat 64 (1881 * t)

private theorem iterA0_zero : iterA0 0 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
  decide

private theorem signExtend12_neg1881 : signExtend12 2215#12 = -BitVec.ofNat 64 1881 := by
  decide

private theorem iterA0_step (t : Nat) :
    iterA0 t + signExtend12 2215#12 = iterA0 (t + 1) := by
  unfold iterA0
  rw [signExtend12_neg1881]
  have hmul : BitVec.ofNat 64 (1881 * (t + 1)) = BitVec.ofNat 64 (1881 * t) + BitVec.ofNat 64 1881 := by
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rw [hmul]
  bv_omega

private theorem iterA0_N : iterA0 numIters = 0#64 := by
  decide

private theorem iterA0_N_pred : iterA0 (numIters - 1) = 1881#64 := by
  decide

private theorem sraiw10_1881 :
    (((1881#64).truncate 32).sshiftRight 10).signExtend 64 = 1#64 := by
  decide

private theorem iterA0_ne_zero {t : Nat} (ht : t < numIters) : iterA0 t ≠ 0#64 := by
  intro heq
  have h0 : BitVec.ofNat 64 DIMENSION_INPUT_BASE = BitVec.ofNat 64 (1881 * t) := by
    unfold iterA0 at heq
    bv_omega
  have hmod : (1881 * t) % 2 ^ 64 = DIMENSION_INPUT_BASE := by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    have hlt : DIMENSION_INPUT_BASE < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt] at this
    exact this.symm
  have hq : 1881 * t = DIMENSION_INPUT_BASE + (1881 * t / 2 ^ 64) * 2 ^ 64 := by
    have := Nat.div_add_mod (1881 * t) (2 ^ 64)
    omega
  set m := 1881 * t / 2 ^ 64
  have hm : m < 4 := by
    have hbound : 1881 * t < DIMENSION_INPUT_BASE + 4 * 2 ^ 64 := by
      unfold numIters DIMENSION_INPUT_BASE at *
      omega
    omega
  unfold DIMENSION_INPUT_BASE at hq
  interval_cases m <;> omega

private theorem exists_mod1881_hit (base : Nat) (hbase_lo : 1024 ≤ base) :
    ∃ r < 1024, ∃ w : Nat, 1 ≤ w ∧ w ≤ 4 ∧
      (w = 4 → 1881 ≤ base + r) ∧
      (base + r) % 1881 =
        match w with
        | 1 => 348
        | 2 => 859
        | 3 => 1370
        | _ => 0 := by
  have hs : base % 1881 < 1881 := Nat.mod_lt _ (by decide)
  by_cases h0 : base % 1881 = 0
  · exact ⟨0, by decide, 4, by decide, by decide, fun _ => by omega, by omega⟩
  · by_cases h1 : base % 1881 ≤ 348
    · exact ⟨348 - base % 1881, by omega, 1, by decide, by decide, fun h => by omega,
        by rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 348 - base % 1881) (by omega),
               show base % 1881 + (348 - base % 1881) = 348 by omega]; rfl⟩
    · by_cases h2 : base % 1881 ≤ 859
      · exact ⟨859 - base % 1881, by omega, 2, by decide, by decide, fun h => by omega,
          by rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 859 - base % 1881) (by omega),
                 show base % 1881 + (859 - base % 1881) = 859 by omega]; rfl⟩
      · by_cases h3 : base % 1881 ≤ 1370
        · exact ⟨1370 - base % 1881, by omega, 3, by decide, by decide, fun h => by omega,
            by rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1370 - base % 1881) (by omega),
                   show base % 1881 + (1370 - base % 1881) = 1370 by omega]; rfl⟩
        · exact ⟨1881 - base % 1881, by omega, 4, by decide, by decide, fun _ => by omega,
            by rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1881 - base % 1881) (by omega),
                   show base % 1881 + (1881 - base % 1881) = 1881 by omega]; rfl⟩

/-- Every target pair `(c0, c1)` with `0 ≤ c0 < 2^18`, `-2^18 < c1 < 2^18`, `(c0, c1) ≠ (0, 0)`
is visited by `iterA0 t` for some `t < numIters`. -/
private theorem exists_targetIdx {c0 c1 : Int}
    (hc0_lo : 0 ≤ c0) (hc0_hi : c0 < (2 : Int) ^ 18)
    (hc1_lo : -(2 : Int) ^ 18 < c1) (hc1_hi : c1 < (2 : Int) ^ 18)
    (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    ∃ t < numIters,
      (((iterA0 t).toNat / 2 ^ 32 : Nat) : Int) = c0 ∧
      (((iterA0 t).truncate 32).toInt / 2 ^ 10) = c1 := by
  -- Construct lo32 ∈ [0, 2^32) with lo32 ≡ 1024 * c1 (mod 2^32)
  set lo32 : Nat := if 0 ≤ c1 then (1024 * c1).toNat else (2 ^ 32 + 1024 * c1).toNat
  have hlo32_bound : lo32 + 1024 ≤ 2 ^ 32 := by
    dsimp only [lo32]; split <;> omega
  set base : Nat := c0.toNat * 2 ^ 32 + lo32
  have hbase_lo : 1024 ≤ base := by
    dsimp only [base, lo32]; split <;> omega
  have hbase_hi : base + 1024 < 2 ^ 64 := by
    dsimp only [base]; omega
  obtain ⟨r, hr, w, hw1, hw4, hw4_ge, hmod_match⟩ := exists_mod1881_hit base hbase_lo
  have hmod_eq : (base + r) % 1881 = (DIMENSION_INPUT_BASE + w * 2 ^ 64) % 1881 := by
    rw [hmod_match]
    interval_cases w <;> decide
  set z := base + r
  have hz_lt : z < 2 ^ 64 := by omega
  have hnumer_ge : z ≤ DIMENSION_INPUT_BASE + w * 2 ^ 64 := by
    have : 1 * 2 ^ 64 ≤ w * 2 ^ 64 := Nat.mul_le_mul_right _ hw1
    omega
  set t := (DIMENSION_INPUT_BASE + w * 2 ^ 64 - z) / 1881
  have hdiv_exact : 1881 * t + z = DIMENSION_INPUT_BASE + w * 2 ^ 64 := by
    have hsub_mod : (DIMENSION_INPUT_BASE + w * 2 ^ 64 - z) % 1881 = 0 := by omega
    omega
  have ht_lt : t < numIters := by
    unfold numIters DIMENSION_INPUT_BASE at *
    by_cases h4 : w = 4
    · have hzge := hw4_ge h4
      omega
    · have : w ≤ 3 := by omega
      omega
  have hiter : iterA0 t = BitVec.ofNat 64 z := by
    unfold iterA0
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt_in : DIMENSION_INPUT_BASE < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt_in, Nat.mod_eq_of_lt hz_lt]
    have hrem : (1881 * t) % 2 ^ 64 = (2 ^ 64 + DIMENSION_INPUT_BASE - z) % 2 ^ 64 := by
      have : 1881 * t + z = DIMENSION_INPUT_BASE + w * 2 ^ 64 := hdiv_exact
      have hsub : 1881 * t = (w - 1) * 2 ^ 64 + (2 ^ 64 + DIMENSION_INPUT_BASE - z) := by omega
      rw [hsub, Nat.mul_add_mod_self_right]
    rw [hrem]
    omega
  refine ⟨t, ht_lt, ?_, ?_⟩
  · rw [hiter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz_lt]
    have hz_eq : z = c0.toNat * 2 ^ 32 + (lo32 + r) := by dsimp only [z, base]; omega
    rw [hz_eq]
    have hdiv : (c0.toNat * 2 ^ 32 + (lo32 + r)) / 2 ^ 32 = c0.toNat := by omega
    rw [hdiv]
    omega
  · rw [hiter]
    have htr : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 (lo32 + r) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hz_lt, Nat.mod_eq_of_lt (by omega : lo32 + r < 2 ^ 32)]
      have hz_eq : z = c0.toNat * 2 ^ 32 + (lo32 + r) := by dsimp only [z, base]; omega
      rw [hz_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have htr_int : BitVec.ofNat 32 (lo32 + r) = BitVec.ofInt 32 (1024 * c1 + r) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_eq_of_lt (by omega : lo32 + r < 2 ^ 32)]
      dsimp only [lo32]
      split
      · have hmod : (1024 * c1 + r) % ((2 ^ 32 : Nat) : Int) = 1024 * c1 + r :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]; omega
      · have hmod : (1024 * c1 + r) % ((2 ^ 32 : Nat) : Int) = 2 ^ 32 + 1024 * c1 + r := by
          rw [show (1024 * c1 + r) % ((2 ^ 32 : Nat) : Int) =
              (1024 * c1 + r + ((2 ^ 32 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) by rw [Int.add_emod_right]]
          rw [show 1024 * c1 + (r : Int) + ((2 ^ 32 : Nat) : Int) = 2 ^ 32 + 1024 * c1 + (r : Int) by push_cast; ring]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]; omega
    rw [htr, htr_int, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    omega

/-! ## Loop invariant and single-iteration symbolic execution -/

def BestInv (outBase : BitVec 64) (ux vx uy vy : Int) (state : State) (found : Bool) (bound : Int) : Prop :=
  (found = false ∧ state.getReg .x20 = 0#64) ∨
  (∃ B c0 c1 : Int,
    0 < B ∧ B ≤ (2 : Int) ^ 63 ∧
    (found = true → B ≤ bound) ∧
    state.getReg .x20 = BitVec.ofInt 64 (-B) ∧
    -(2 : Int) ^ 31 ≤ c0 * ux + c1 * vx ∧ c0 * ux + c1 * vx < (2 : Int) ^ 31 ∧
    -(2 : Int) ^ 31 ≤ c0 * uy + c1 * vy ∧ c0 * uy + c1 * vy < (2 : Int) ^ 31 ∧
    (c0 * ux + c1 * vx) * (c0 * ux + c1 * vx) + (c0 * uy + c1 * vy) * (c0 * uy + c1 * vy) = B ∧
    state.getMem outBase = BitVec.ofInt 64 (c0 * ux + c1 * vx) ∧
    state.getMem (outBase + 8) = BitVec.ofInt 64 (c0 * uy + c1 * vy))

private theorem BestInv.weaken_false {outBase : BitVec 64} {ux vx uy vy bound : Int} {state : State}
    (h : BestInv outBase ux vx uy vy state false bound) :
    BestInv outBase ux vx uy vy state false bound := h

private theorem BestInv.preserve_regs {outBase : BitVec 64} {ux vx uy vy bound : Int}
    {s1 s2 : State} {f : Bool}
    (h : BestInv outBase ux vx uy vy s1 f bound)
    (hx20 : s2.getReg .x20 = s1.getReg .x20)
    (hm0 : s2.getMem outBase = s1.getMem outBase)
    (hm1 : s2.getMem (outBase + 8) = s1.getMem (outBase + 8)) :
    BestInv outBase ux vx uy vy s2 f bound := by
  rcases h with ⟨hf, h20⟩ | ⟨B, c0, c1, hB1, hB2, hB3, h20, hx1, hx2, hy1, hy2, hnorm, h0, h1⟩
  · left; exact ⟨hf, by rw [hx20, h20]⟩
  · right; exact ⟨B, c0, c1, hB1, hB2, hB3, by rw [hx20, h20], hx1, hx2, hy1, hy2, hnorm,
      by rw [hm0, h0], by rw [hm1, h1]⟩

structure LoopInv (outBase : BitVec 64) (ux vx uy vy : Int) (targetIdx : Nat) (targetNorm : Int)
    (t : Nat) (state : State) : Prop where
  pc_eq : state.pc = 0x1010#64
  a0_eq : state.getReg .x10 = iterA0 t
  a1_eq : state.getReg .x11 = outBase
  ux_eq : state.getReg .x8 = BitVec.ofInt 64 ux
  vx_eq : state.getReg .x9 = BitVec.ofInt 64 vx
  uy_eq : state.getReg .x18 = BitVec.ofInt 64 uy
  vy_eq : state.getReg .x19 = BitVec.ofInt 64 vy
  best_ok : BestInv outBase ux vx uy vy state (decide (targetIdx < t)) targetNorm

/-- Execute the tail instructions 24 (`addi x10, x10, -1881`) and 25 (`bne x10, x0, -84`)
from `pc = 0x1060` in 2 cycles. -/
private theorem loop_tail {regions : MemoryRegions} {outBase : BitVec 64}
    {ux vx uy vy targetNorm : Int} {targetIdx t : Nat}
    (htarget : targetIdx < numIters) (ht : t < numIters)
    (s : State)
    (hpc : s.pc = 0x1060#64)
    (ha0 : s.getReg .x10 = iterA0 t)
    (ha1 : s.getReg .x11 = outBase)
    (hux : s.getReg .x8 = BitVec.ofInt 64 ux)
    (hvx : s.getReg .x9 = BitVec.ofInt 64 vx)
    (huy : s.getReg .x18 = BitVec.ofInt 64 uy)
    (hvy : s.getReg .x19 = BitVec.ofInt 64 vy)
    (ht0_last : t + 1 = numIters → s.getReg .x5 = 1#64)
    (hbest : BestInv outBase ux vx uy vy s (decide (targetIdx < t + 1)) targetNorm) :
    ∃ s', GuardedRunsLE regions image s s' 2 ∧
      (t + 1 < numIters → LoopInv outBase ux vx uy vy targetIdx targetNorm (t + 1) s') ∧
      (t + 1 = numIters → s'.pc = 0x1068#64 ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x5 = 1#64 ∧
        BestInv outBase ux vx uy vy s' true targetNorm) := by
  -- Step 24: addi x10, x10, -1881
  set s1 := execInstrBr s (.ADDI .x10 .x10 (BitVec.ofInt 12 (-1881))) with hs1
  have hr1 : GuardedRunsLE regions image s s1 1 :=
    GuardedRunsLE.ordinary (fetch_24 s hpc) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs1])
  have hpc1 : s1.pc = 0x1064#64 := by simp [hs1, execInstrBr, hpc, pc_setPC, pc_setReg]
  have ha0_1 : s1.getReg .x10 = iterA0 (t + 1) := by
    simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0, iterA0_step]
  have ha1_1 : s1.getReg .x11 = outBase := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, ha1]
  have hux_1 : s1.getReg .x8 = BitVec.ofInt 64 ux := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, hux]
  have hvx_1 : s1.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, hvx]
  have huy_1 : s1.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, huy]
  have hvy_1 : s1.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, hvy]
  have ht0_1 : s1.getReg .x5 = s.getReg .x5 := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne]
  have hbest_1 : BestInv outBase ux vx uy vy s1 (decide (targetIdx < t + 1)) targetNorm :=
    hbest.preserve_regs
      (by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne])
      (by simp [hs1, execInstrBr, getMem_setPC, getMem_setReg])
      (by simp [hs1, execInstrBr, getMem_setPC, getMem_setReg])
  -- Step 25: bne x10, x0, -84
  set s2 := execInstrBr s1 (.BNE .x10 .x0 (BitVec.ofInt 13 (-84))) with hs2
  have hr2 : GuardedRunsLE regions image s1 s2 1 :=
    GuardedRunsLE.ordinary (fetch_25 s1 hpc1) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs2])
  refine ⟨s2, hr1.thenDo hr2, ?_, ?_⟩
  · intro hlt
    have hne : s1.getReg .x10 ≠ s1.getReg .x0 := by
      rw [ha0_1, getReg_x0]
      exact iterA0_ne_zero hlt
    have hs2_eq : s2 = s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-84))) :=
      exec_bne_true s1 .x10 .x0 _ hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs2_eq, pc_setPC, hpc1]; decide
    · rw [hs2_eq, getReg_setPC, ha0_1]
    · rw [hs2_eq, getReg_setPC, ha1_1]
    · rw [hs2_eq, getReg_setPC, hux_1]
    · rw [hs2_eq, getReg_setPC, hvx_1]
    · rw [hs2_eq, getReg_setPC, huy_1]
    · rw [hs2_eq, getReg_setPC, hvy_1]
    · exact hbest_1.preserve_regs (by rw [hs2_eq, getReg_setPC])
        (by rw [hs2_eq, getMem_setPC]) (by rw [hs2_eq, getMem_setPC])
  · intro heq
    have hzero : s1.getReg .x10 = s1.getReg .x0 := by
      rw [ha0_1, heq, iterA0_N, getReg_x0]
    have hs2_eq : s2 = s1.setPC (s1.pc + 4) := exec_bne_false s1 .x10 .x0 _ hzero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs2_eq, pc_setPC, hpc1]; decide
    · rw [hs2_eq, getReg_setPC, ha0_1, heq, iterA0_N]
    · rw [hs2_eq, getReg_setPC, ht0_1, ht0_last heq]
    · have hlt_t : decide (targetIdx < t + 1) = true := by
        rw [heq]; exact decide_eq_true htarget
      rw [hlt_t] at hbest_1
      exact hbest_1.preserve_regs (by rw [hs2_eq, getReg_setPC])
        (by rw [hs2_eq, getMem_setPC]) (by rw [hs2_eq, getMem_setPC])

/-- One full iteration of the enumeration loop from `pc = 0x1010` in at most 28 cycles. -/
private theorem loop_step {regions : MemoryRegions} {outBase : BitVec 64}
    {ux vx uy vy targetNorm : Int} {targetIdx t : Nat}
    (htarget : targetIdx < numIters) (ht : t < numIters)
    (hux_b : |ux| < (2 : Int) ^ 17) (hvx_b : |vx| < (2 : Int) ^ 17)
    (huy_b : |uy| < (2 : Int) ^ 17) (hvy_b : |vy| < (2 : Int) ^ 17)
    (htarget_hit : t = targetIdx →
      let c0 : Int := ((iterA0 t).toNat / 2 ^ 32 : Nat)
      let c1 : Int := ((iterA0 t).truncate 32).toInt / 2 ^ 10
      let tx := c0 * ux + c1 * vx
      let ty := c0 * uy + c1 * vy
      (-(2 : Int) ^ 31 ≤ tx) ∧ tx < (2 : Int) ^ 31 ∧
      (-(2 : Int) ^ 31 ≤ ty) ∧ ty < (2 : Int) ^ 31 ∧
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = targetNorm)
    (hacc0 : accessValid (outBase + signExtend12 0) 8 = true)
    (hacc1 : accessValid (outBase + signExtend12 8) 8 = true)
    (hperm0 : regions.permits image (outBase + signExtend12 0).toNat 8 true = true)
    (hperm1 : regions.permits image (outBase + signExtend12 8).toNat 8 true = true)
    (s : State) (hinv : LoopInv outBase ux vx uy vy targetIdx targetNorm t s) :
    ∃ s', GuardedRunsLE regions image s s' 28 ∧
      (t + 1 < numIters → LoopInv outBase ux vx uy vy targetIdx targetNorm (t + 1) s') ∧
      (t + 1 = numIters → s'.pc = 0x1068#64 ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x5 = 1#64 ∧
        BestInv outBase ux vx uy vy s' true targetNorm) := by
  set c0 : Int := (((iterA0 t).toNat / 2 ^ 32 : Nat) : Int)
  set c1 : Int := ((iterA0 t).truncate 32).toInt / 2 ^ 10
  have hc0_lo : 0 ≤ c0 := Int.natCast_nonneg _
  have hc0_hi : c0 < (2 : Int) ^ 32 := by
    have hlt := (iterA0 t).isLt
    dsimp only [c0]; omega
  have hc1_b := sraiw10_bounds (iterA0 t)
  set tx : Int := c0 * ux + c1 * vx
  set ty : Int := c0 * uy + c1 * vy
  have htx_lo : -(2 : Int) ^ 63 ≤ tx := by
    have h1 : -(2 : Int) ^ 17 < ux ∧ ux < (2 : Int) ^ 17 := abs_lt.mp hux_b
    have h2 : -(2 : Int) ^ 17 < vx ∧ vx < (2 : Int) ^ 17 := abs_lt.mp hvx_b
    dsimp only [tx]; nlinarith
  have htx_hi : tx < (2 : Int) ^ 63 := by
    have h1 : -(2 : Int) ^ 17 < ux ∧ ux < (2 : Int) ^ 17 := abs_lt.mp hux_b
    have h2 : -(2 : Int) ^ 17 < vx ∧ vx < (2 : Int) ^ 17 := abs_lt.mp hvx_b
    dsimp only [tx]; nlinarith
  have hty_lo : -(2 : Int) ^ 63 ≤ ty := by
    have h1 : -(2 : Int) ^ 17 < uy ∧ uy < (2 : Int) ^ 17 := abs_lt.mp huy_b
    have h2 : -(2 : Int) ^ 17 < vy ∧ vy < (2 : Int) ^ 17 := abs_lt.mp hvy_b
    dsimp only [ty]; nlinarith
  have hty_hi : ty < (2 : Int) ^ 63 := by
    have h1 : -(2 : Int) ^ 17 < uy ∧ uy < (2 : Int) ^ 17 := abs_lt.mp huy_b
    have h2 : -(2 : Int) ^ 17 < vy ∧ vy < (2 : Int) ^ 17 := abs_lt.mp hvy_b
    dsimp only [ty]; nlinarith
  -- Step 4: srli x6, x10, 32 (1 cyc)
  set s4 := execInstrBr s (.SRLI .x6 .x10 32#6) with hs4
  have hr4 : GuardedRunsLE regions image s s4 1 :=
    GuardedRunsLE.ordinary (fetch_4 s hinv.pc_eq) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs4])
  have hpc4 : s4.pc = 0x1014#64 := by simp [hs4, execInstrBr, hinv.pc_eq, pc_setPC, pc_setReg]
  have hx6_4 : s4.getReg .x6 = BitVec.ofInt 64 c0 := by
    simp only [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq, hinv.a0_eq]
    rw [show (32#6 : BitVec 6).toNat = 32 by rfl]
    exact srli32_eq_ofInt (iterA0 t)
  have ha0_4 : s4.getReg .x10 = iterA0 t := by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, hinv.a0_eq]
  have ha1_4 : s4.getReg .x11 = outBase := by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, hinv.a1_eq]
  have hux_4 : s4.getReg .x8 = BitVec.ofInt 64 ux := by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, hinv.ux_eq]
  have hvx_4 : s4.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, hinv.vx_eq]
  have huy_4 : s4.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, hinv.uy_eq]
  have hvy_4 : s4.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, hinv.vy_eq]
  have hbest_4 : BestInv outBase ux vx uy vy s4 (decide (targetIdx < t)) targetNorm :=
    hinv.best_ok.preserve_regs
      (by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne])
      (by simp [hs4, execInstrBr, getMem_setPC, getMem_setReg])
      (by simp [hs4, execInstrBr, getMem_setPC, getMem_setReg])
  -- Step 5: sraiw x5, x10, 10 (1 cyc)
  set s5 := (s4.setReg .x5 ((((s4.getReg .x10).truncate 32).sshiftRight (10#5).toNat).signExtend 64)).setPC (s4.pc + 4) with hs5
  have hr5 : GuardedRunsLE regions image s4 s5 1 :=
    GuardedRunsLE.ordinary (fetch_5 s4 hpc4) rfl (by simp [ordinaryStep, hs5])
  have hpc5 : s5.pc = 0x1018#64 := by simp [hs5, hpc4, pc_setPC]
  have hx5_5 : s5.getReg .x5 = BitVec.ofInt 64 c1 := by
    simp only [hs5, getReg_setPC, getReg_setReg_eq, ha0_4]
    rw [show (10#5 : BitVec 5).toNat = 10 by rfl]
    exact sraiw10_eq_ofInt (iterA0 t)
  have ht0_last_5 : t + 1 = numIters → s5.getReg .x5 = 1#64 := by
    intro heq
    have ht_eq : t = numIters - 1 := by omega
    simp only [hs5, getReg_setPC, getReg_setReg_eq, ha0_4, ht_eq, iterA0_N_pred]
    rw [show (10#5 : BitVec 5).toNat = 10 by rfl]
    exact sraiw10_1881
  have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 c0 := by simp [hs5, getReg_setPC, getReg_setReg_ne, hx6_4]
  have ha0_5 : s5.getReg .x10 = iterA0 t := by simp [hs5, getReg_setPC, getReg_setReg_ne, ha0_4]
  have ha1_5 : s5.getReg .x11 = outBase := by simp [hs5, getReg_setPC, getReg_setReg_ne, ha1_4]
  have hux_5 : s5.getReg .x8 = BitVec.ofInt 64 ux := by simp [hs5, getReg_setPC, getReg_setReg_ne, hux_4]
  have hvx_5 : s5.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs5, getReg_setPC, getReg_setReg_ne, hvx_4]
  have huy_5 : s5.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs5, getReg_setPC, getReg_setReg_ne, huy_4]
  have hvy_5 : s5.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs5, getReg_setPC, getReg_setReg_ne, hvy_4]
  have hbest_5 : BestInv outBase ux vx uy vy s5 (decide (targetIdx < t)) targetNorm :=
    hbest_4.preserve_regs (by simp [hs5, getReg_setPC, getReg_setReg_ne])
      (by simp [hs5, getMem_setPC, getMem_setReg]) (by simp [hs5, getMem_setPC, getMem_setReg])
  -- Steps 6, 7, 8: mul x7, x6, x8 (2); mul x28, x5, x9 (2); add x29, x7, x28 (1)
  set s6 := execInstrBr s5 (.MUL .x7 .x6 .x8) with hs6
  have hr6 : GuardedRunsLE regions image s5 s6 2 :=
    GuardedRunsLE.ordinary (fetch_6 s5 hpc5) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs6])
  have hpc6 : s6.pc = 0x101c#64 := by simp [hs6, execInstrBr, hpc5, pc_setPC, pc_setReg]
  have hx7_6 : s6.getReg .x7 = BitVec.ofInt 64 (c0 * ux) := by
    simp only [hs6, execInstrBr, getReg_setPC, hx6_5, hux_5, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  set s7 := execInstrBr s6 (.MUL .x28 .x5 .x9) with hs7
  have hr7 : GuardedRunsLE regions image s6 s7 2 :=
    GuardedRunsLE.ordinary (fetch_7 s6 hpc6) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs7])
  have hpc7 : s7.pc = 0x1020#64 := by simp [hs7, execInstrBr, hpc6, pc_setPC, pc_setReg]
  have hx28_7 : s7.getReg .x28 = BitVec.ofInt 64 (c1 * vx) := by
    have hx5_6 : s6.getReg .x5 = BitVec.ofInt 64 c1 := by simp [hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, hx5_5]
    have hvx_6 : s6.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, hvx_5]
    simp only [hs7, execInstrBr, getReg_setPC, hx5_6, hvx_6, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  have hx7_7 : s7.getReg .x7 = BitVec.ofInt 64 (c0 * ux) := by simp [hs7, execInstrBr, getReg_setPC, getReg_setReg_ne, hx7_6]
  set s8 := execInstrBr s7 (.ADD .x29 .x7 .x28) with hs8
  have hr8 : GuardedRunsLE regions image s7 s8 1 :=
    GuardedRunsLE.ordinary (fetch_8 s7 hpc7) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs8])
  have hpc8 : s8.pc = 0x1024#64 := by simp [hs8, execInstrBr, hpc7, pc_setPC, pc_setReg]
  have hx29_8 : s8.getReg .x29 = BitVec.ofInt 64 tx := by
    simp only [hs8, execInstrBr, getReg_setPC, hx7_7, hx28_7, ← BitVec.ofInt_add]
    exact getReg_setReg_eq _ _ _ (by decide)
  -- Step 9: addiw x7, x29, 0 (1 cyc)
  set s9 := execInstrBr s8 (.ADDIW .x7 .x29 0#12) with hs9
  have hr9 : GuardedRunsLE regions image s8 s9 1 :=
    GuardedRunsLE.ordinary (fetch_9 s8 hpc8) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs9])
  have hpc9 : s9.pc = 0x1028#64 := by simp [hs9, execInstrBr, hpc8, pc_setPC, pc_setReg]
  have hx29_9 : s9.getReg .x29 = BitVec.ofInt 64 tx := by simp [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne, hx29_8]
  have hx7_9 : s9.getReg .x7 = (((BitVec.ofInt 64 tx).truncate 32) + ((signExtend12 0).truncate 32)).signExtend 64 := by
    simp [hs9, execInstrBr, getReg_setPC, getReg_setReg_eq, hx29_8]
  have hx5_9 : s9.getReg .x5 = s5.getReg .x5 := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne]
  have hx6_9 : s9.getReg .x6 = BitVec.ofInt 64 c0 := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, hx6_5]
  have ha0_9 : s9.getReg .x10 = iterA0 t := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, ha0_5]
  have ha1_9 : s9.getReg .x11 = outBase := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, ha1_5]
  have hux_9 : s9.getReg .x8 = BitVec.ofInt 64 ux := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, hux_5]
  have hvx_9 : s9.getReg .x9 = BitVec.ofInt 64 vx := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, hvx_5]
  have huy_9 : s9.getReg .x18 = BitVec.ofInt 64 uy := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, huy_5]
  have hvy_9 : s9.getReg .x19 = BitVec.ofInt 64 vy := by
    simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne, hvy_5]
  have hbest_9 : BestInv outBase ux vx uy vy s9 (decide (targetIdx < t)) targetNorm :=
    hbest_5.preserve_regs
      (by simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setPC, getReg_setReg_ne])
      (by simp [hs9, hs8, hs7, hs6, execInstrBr, getMem_setPC, getMem_setReg])
      (by simp [hs9, hs8, hs7, hs6, execInstrBr, getMem_setPC, getMem_setReg])
  -- Step 10: bne x7, x29, +56 (1 cyc)
  set s10 := execInstrBr s9 (.BNE .x7 .x29 (BitVec.ofInt 13 56)) with hs10
  have hr10 : GuardedRunsLE regions image s9 s10 1 :=
    GuardedRunsLE.ordinary (fetch_10 s9 hpc9) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs10])
  have hr_to10 : GuardedRunsLE regions image s s10 9 :=
    (((((hr4.thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10
  by_cases htx_ok : s9.getReg .x7 ≠ s9.getReg .x29
  · -- Branch taken -> 0x1060
    have hs10_eq : s10 = s9.setPC (s9.pc + signExtend13 (BitVec.ofInt 13 56)) :=
      exec_bne_true s9 .x7 .x29 _ htx_ok
    have hne_target : t ≠ targetIdx := by
      intro heq
      have hhit := htarget_hit heq
      have hsame : s9.getReg .x7 = s9.getReg .x29 := by
        rw [hx7_9, hx29_9]
        exact addiw0_eq_of_bounds hhit.1 hhit.2.1
      exact htx_ok hsame
    have hdec_eq : decide (targetIdx < t + 1) = decide (targetIdx < t) := by
      by_cases hlt : targetIdx < t
      · simp [hlt, show targetIdx < t + 1 by omega]
      · simp [hlt, show ¬ targetIdx < t + 1 by omega]
    have hbest_10 : BestInv outBase ux vx uy vy s10 (decide (targetIdx < t + 1)) targetNorm := by
      rw [hdec_eq]
      exact hbest_9.preserve_regs (by rw [hs10_eq, getReg_setPC])
        (by rw [hs10_eq, getMem_setPC]) (by rw [hs10_eq, getMem_setPC])
    obtain ⟨sf, hrf, hlt_f, heq_f⟩ := loop_tail htarget ht s10
      (by rw [hs10_eq, pc_setPC, hpc9]; decide)
      (by rw [hs10_eq, getReg_setPC, ha0_9])
      (by rw [hs10_eq, getReg_setPC, ha1_9])
      (by rw [hs10_eq, getReg_setPC, hux_9])
      (by rw [hs10_eq, getReg_setPC, hvx_9])
      (by rw [hs10_eq, getReg_setPC, huy_9])
      (by rw [hs10_eq, getReg_setPC, hvy_9])
      (fun h => by rw [hs10_eq, getReg_setPC, hx5_9]; exact ht0_last_5 h)
      hbest_10
    exact ⟨sf, (hr_to10.thenDo hrf).mono (by decide), hlt_f, heq_f⟩
  · -- Fall through: tx fits in int32
    push_neg at htx_ok
    have hs10_eq : s10 = s9.setPC (s9.pc + 4) := exec_bne_false s9 .x7 .x29 _ htx_ok
    have htx_b : -(2 : Int) ^ 31 ≤ tx ∧ tx < (2 : Int) ^ 31 := by
      rw [hx7_9, hx29_9] at htx_ok
      exact bounds_of_addiw0_eq htx_lo htx_hi htx_ok
    have hpc10 : s10.pc = 0x102c#64 := by rw [hs10_eq, pc_setPC, hpc9]; decide
    -- Steps 11, 12, 13: mul x7, x6, x18 (2); mul x28, x5, x19 (2); add x30, x7, x28 (1)
    set s11 := execInstrBr s10 (.MUL .x7 .x6 .x18) with hs11
    have hr11 : GuardedRunsLE regions image s10 s11 2 :=
      GuardedRunsLE.ordinary (fetch_11 s10 hpc10) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs11])
    have hpc11 : s11.pc = 0x1030#64 := by simp [hs11, execInstrBr, hpc10, pc_setPC, pc_setReg]
    have hx7_11 : s11.getReg .x7 = BitVec.ofInt 64 (c0 * uy) := by
      have hx6_10 : s10.getReg .x6 = BitVec.ofInt 64 c0 := by rw [hs10_eq, getReg_setPC, hx6_9]
      have huy_10 : s10.getReg .x18 = BitVec.ofInt 64 uy := by rw [hs10_eq, getReg_setPC, huy_9]
      simp only [hs11, execInstrBr, getReg_setPC, hx6_10, huy_10, ← BitVec.ofInt_mul]
      exact getReg_setReg_eq _ _ _ (by decide)
    set s12 := execInstrBr s11 (.MUL .x28 .x5 .x19) with hs12
    have hr12 : GuardedRunsLE regions image s11 s12 2 :=
      GuardedRunsLE.ordinary (fetch_12 s11 hpc11) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs12])
    have hpc12 : s12.pc = 0x1034#64 := by simp [hs12, execInstrBr, hpc11, pc_setPC, pc_setReg]
    have hx28_12 : s12.getReg .x28 = BitVec.ofInt 64 (c1 * vy) := by
      have hx5_11 : s11.getReg .x5 = BitVec.ofInt 64 c1 := by
        simp [hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hx5_9, hx5_5]
      have hvy_11 : s11.getReg .x19 = BitVec.ofInt 64 vy := by
        simp [hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hvy_9]
      simp only [hs12, execInstrBr, getReg_setPC, hx5_11, hvy_11, ← BitVec.ofInt_mul]
      exact getReg_setReg_eq _ _ _ (by decide)
    have hx7_12 : s12.getReg .x7 = BitVec.ofInt 64 (c0 * uy) := by
      simp [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne, hx7_11]
    set s13 := execInstrBr s12 (.ADD .x30 .x7 .x28) with hs13
    have hr13 : GuardedRunsLE regions image s12 s13 1 :=
      GuardedRunsLE.ordinary (fetch_13 s12 hpc12) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs13])
    have hpc13 : s13.pc = 0x1038#64 := by simp [hs13, execInstrBr, hpc12, pc_setPC, pc_setReg]
    have hx30_13 : s13.getReg .x30 = BitVec.ofInt 64 ty := by
      simp only [hs13, execInstrBr, getReg_setPC, hx7_12, hx28_12, ← BitVec.ofInt_add]
      exact getReg_setReg_eq _ _ _ (by decide)
    -- Step 14: addiw x7, x30, 0 (1 cyc)
    set s14 := execInstrBr s13 (.ADDIW .x7 .x30 0#12) with hs14
    have hr14 : GuardedRunsLE regions image s13 s14 1 :=
      GuardedRunsLE.ordinary (fetch_14 s13 hpc13) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs14])
    have hpc14 : s14.pc = 0x103c#64 := by simp [hs14, execInstrBr, hpc13, pc_setPC, pc_setReg]
    have hx30_14 : s14.getReg .x30 = BitVec.ofInt 64 ty := by
      simp [hs14, execInstrBr, getReg_setPC, getReg_setReg_ne, hx30_13]
    have hx7_14 : s14.getReg .x7 = (((BitVec.ofInt 64 ty).truncate 32) + ((signExtend12 0).truncate 32)).signExtend 64 := by
      simp [hs14, execInstrBr, getReg_setPC, getReg_setReg_eq, hx30_13]
    have hx29_14 : s14.getReg .x29 = BitVec.ofInt 64 tx := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hx29_9]
    have hx5_14 : s14.getReg .x5 = s5.getReg .x5 := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hx5_9]
    have ha0_14 : s14.getReg .x10 = iterA0 t := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, ha0_9]
    have ha1_14 : s14.getReg .x11 = outBase := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, ha1_9]
    have hux_14 : s14.getReg .x8 = BitVec.ofInt 64 ux := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hux_9]
    have hvx_14 : s14.getReg .x9 = BitVec.ofInt 64 vx := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hvx_9]
    have huy_14 : s14.getReg .x18 = BitVec.ofInt 64 uy := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, huy_9]
    have hvy_14 : s14.getReg .x19 = BitVec.ofInt 64 vy := by
      simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq, hvy_9]
    have hbest_14 : BestInv outBase ux vx uy vy s14 (decide (targetIdx < t)) targetNorm :=
      hbest_9.preserve_regs
        (by simp [hs14, hs13, hs12, hs11, execInstrBr, getReg_setPC, getReg_setReg_ne, hs10_eq])
        (by simp [hs14, hs13, hs12, hs11, execInstrBr, getMem_setPC, getMem_setReg, hs10_eq])
        (by simp [hs14, hs13, hs12, hs11, execInstrBr, getMem_setPC, getMem_setReg, hs10_eq])
    -- Step 15: bne x7, x30, +36 (1 cyc)
    set s15 := execInstrBr s14 (.BNE .x7 .x30 (BitVec.ofInt 13 36)) with hs15
    have hr15 : GuardedRunsLE regions image s14 s15 1 :=
      GuardedRunsLE.ordinary (fetch_15 s14 hpc14) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs15])
    have hr_to15 : GuardedRunsLE regions image s s15 16 :=
      ((((hr_to10.thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14).thenDo hr15
    by_cases hty_ok : s14.getReg .x7 ≠ s14.getReg .x30
    · -- Branch taken -> 0x1060
      have hs15_eq : s15 = s14.setPC (s14.pc + signExtend13 (BitVec.ofInt 13 36)) :=
        exec_bne_true s14 .x7 .x30 _ hty_ok
      have hne_target : t ≠ targetIdx := by
        intro heq
        have hhit := htarget_hit heq
        have hsame : s14.getReg .x7 = s14.getReg .x30 := by
          rw [hx7_14, hx30_14]
          exact addiw0_eq_of_bounds hhit.2.2.1 hhit.2.2.2.1
        exact hty_ok hsame
      have hdec_eq : decide (targetIdx < t + 1) = decide (targetIdx < t) := by
        by_cases hlt : targetIdx < t
        · simp [hlt, show targetIdx < t + 1 by omega]
        · simp [hlt, show ¬ targetIdx < t + 1 by omega]
      have hbest_15 : BestInv outBase ux vx uy vy s15 (decide (targetIdx < t + 1)) targetNorm := by
        rw [hdec_eq]
        exact hbest_14.preserve_regs (by rw [hs15_eq, getReg_setPC])
          (by rw [hs15_eq, getMem_setPC]) (by rw [hs15_eq, getMem_setPC])
      obtain ⟨sf, hrf, hlt_f, heq_f⟩ := loop_tail htarget ht s15
        (by rw [hs15_eq, pc_setPC, hpc14]; decide)
        (by rw [hs15_eq, getReg_setPC, ha0_14])
        (by rw [hs15_eq, getReg_setPC, ha1_14])
        (by rw [hs15_eq, getReg_setPC, hux_14])
        (by rw [hs15_eq, getReg_setPC, hvx_14])
        (by rw [hs15_eq, getReg_setPC, huy_14])
        (by rw [hs15_eq, getReg_setPC, hvy_14])
        (fun h => by rw [hs15_eq, getReg_setPC, hx5_14]; exact ht0_last_5 h)
        hbest_15
      exact ⟨sf, (hr_to15.thenDo hrf).mono (by decide), hlt_f, heq_f⟩
    · -- Fall through: ty fits in int32
      push_neg at hty_ok
      have hs15_eq : s15 = s14.setPC (s14.pc + 4) := exec_bne_false s14 .x7 .x30 _ hty_ok
      have hty_b : -(2 : Int) ^ 31 ≤ ty ∧ ty < (2 : Int) ^ 31 := by
        rw [hx7_14, hx30_14] at hty_ok
        exact bounds_of_addiw0_eq hty_lo hty_hi hty_ok
      have hpc15 : s15.pc = 0x1040#64 := by rw [hs15_eq, pc_setPC, hpc14]; decide
      set n : Int := tx * tx + ty * ty
      have hn_lo : 0 ≤ n := by dsimp only [n]; nlinarith
      have hn_hi : n ≤ (2 : Int) ^ 63 := by
        have h1 : tx * tx ≤ (2 : Int) ^ 62 := by nlinarith
        have h2 : ty * ty ≤ (2 : Int) ^ 62 := by nlinarith
        dsimp only [n]; omega
      -- Steps 16, 17, 18, 19: mul x7, x29, x29 (2); mul x28, x30, x30 (2); add x31, x7, x28 (1); sub x31, x0, x31 (1)
      set s16 := execInstrBr s15 (.MUL .x7 .x29 .x29) with hs16
      have hr16 : GuardedRunsLE regions image s15 s16 2 :=
        GuardedRunsLE.ordinary (fetch_16 s15 hpc15) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs16])
      have hpc16 : s16.pc = 0x1044#64 := by simp [hs16, execInstrBr, hpc15, pc_setPC, pc_setReg]
      have hx7_16 : s16.getReg .x7 = BitVec.ofInt 64 (tx * tx) := by
        have hx29_15 : s15.getReg .x29 = BitVec.ofInt 64 tx := by rw [hs15_eq, getReg_setPC, hx29_14]
        simp only [hs16, execInstrBr, getReg_setPC, hx29_15, ← BitVec.ofInt_mul]
        exact getReg_setReg_eq _ _ _ (by decide)
      set s17 := execInstrBr s16 (.MUL .x28 .x30 .x30) with hs17
      have hr17 : GuardedRunsLE regions image s16 s17 2 :=
        GuardedRunsLE.ordinary (fetch_17 s16 hpc16) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs17])
      have hpc17 : s17.pc = 0x1048#64 := by simp [hs17, execInstrBr, hpc16, pc_setPC, pc_setReg]
      have hx28_17 : s17.getReg .x28 = BitVec.ofInt 64 (ty * ty) := by
        have hx30_16 : s16.getReg .x30 = BitVec.ofInt 64 ty := by
          simp [hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hx30_14]
        simp only [hs17, execInstrBr, getReg_setPC, hx30_16, ← BitVec.ofInt_mul]
        exact getReg_setReg_eq _ _ _ (by decide)
      have hx7_17 : s17.getReg .x7 = BitVec.ofInt 64 (tx * tx) := by
        simp [hs17, execInstrBr, getReg_setPC, getReg_setReg_ne, hx7_16]
      set s18 := execInstrBr s17 (.ADD .x31 .x7 .x28) with hs18
      have hr18 : GuardedRunsLE regions image s17 s18 1 :=
        GuardedRunsLE.ordinary (fetch_18 s17 hpc17) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs18])
      have hpc18 : s18.pc = 0x104c#64 := by simp [hs18, execInstrBr, hpc17, pc_setPC, pc_setReg]
      have hx31_18 : s18.getReg .x31 = BitVec.ofInt 64 n := by
        simp only [hs18, execInstrBr, getReg_setPC, hx7_17, hx28_17, ← BitVec.ofInt_add]
        exact getReg_setReg_eq _ _ _ (by decide)
      set s19 := execInstrBr s18 (.SUB .x31 .x0 .x31) with hs19
      have hr19 : GuardedRunsLE regions image s18 s19 1 :=
        GuardedRunsLE.ordinary (fetch_19 s18 hpc18) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs19])
      have hpc19 : s19.pc = 0x1050#64 := by simp [hs19, execInstrBr, hpc18, pc_setPC, pc_setReg]
      have hx31_19 : s19.getReg .x31 = BitVec.ofInt 64 (-n) := by
        simp only [hs19, execInstrBr, getReg_setPC, getReg_setReg_eq, getReg_x0, hx31_18]
        change BitVec.ofInt 64 0 - BitVec.ofInt 64 n = BitVec.ofInt 64 (-n)
        rw [ofInt_sub]; simp
      have hx29_19 : s19.getReg .x29 = BitVec.ofInt 64 tx := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hx29_14]
      have hx30_19 : s19.getReg .x30 = BitVec.ofInt 64 ty := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hx30_14]
      have hx5_19 : s19.getReg .x5 = s5.getReg .x5 := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hx5_14]
      have ha0_19 : s19.getReg .x10 = iterA0 t := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, ha0_14]
      have ha1_19 : s19.getReg .x11 = outBase := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, ha1_14]
      have hux_19 : s19.getReg .x8 = BitVec.ofInt 64 ux := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hux_14]
      have hvx_19 : s19.getReg .x9 = BitVec.ofInt 64 vx := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hvx_14]
      have huy_19 : s19.getReg .x18 = BitVec.ofInt 64 uy := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, huy_14]
      have hvy_19 : s19.getReg .x19 = BitVec.ofInt 64 vy := by
        simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq, hvy_14]
      have hbest_19 : BestInv outBase ux vx uy vy s19 (decide (targetIdx < t)) targetNorm :=
        hbest_14.preserve_regs
          (by simp [hs19, hs18, hs17, hs16, execInstrBr, getReg_setPC, getReg_setReg_ne, hs15_eq])
          (by simp [hs19, hs18, hs17, hs16, execInstrBr, getMem_setPC, getMem_setReg, hs15_eq])
          (by simp [hs19, hs18, hs17, hs16, execInstrBr, getMem_setPC, getMem_setReg, hs15_eq])
      -- Step 20: bgeu x20, x31, +16 (1 cyc)
      set s20 := execInstrBr s19 (.BGEU .x20 .x31 (BitVec.ofInt 13 16)) with hs20
      have hr20 : GuardedRunsLE regions image s19 s20 1 :=
        GuardedRunsLE.ordinary (fetch_20 s19 hpc19) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs20])
      have hr_to20 : GuardedRunsLE regions image s s20 23 :=
        ((((hr_to15.thenDo hr16).thenDo hr17).thenDo hr18).thenDo hr19).thenDo hr20
      by_cases hskip : (s19.getReg .x31).toNat ≤ (s19.getReg .x20).toNat
      · -- Branch taken: skip update -> 0x1060
        have hs20_eq : s20 = s19.setPC (s19.pc + signExtend13 (BitVec.ofInt 13 16)) :=
          exec_bgeu_true s19 .x20 .x31 _ hskip
        have hbest_19_next : BestInv outBase ux vx uy vy s19 (decide (targetIdx < t + 1)) targetNorm := by
          by_cases heq_t : t = targetIdx
          · have hhit := htarget_hit heq_t
            have hn_gt0 : 0 < n := hhit.2.2.2.2.1
            have hn_pos : 1 ≤ n := by omega
            have hn_eq : n = targetNorm := hhit.2.2.2.2.2
            have hx31_nat : (s19.getReg .x31).toNat = 2 ^ 64 - n.toNat := by
              rw [hx31_19]; exact ofInt_neg_norm_toNat hn_pos hn_hi
            rcases hbest_19 with ⟨_, h20_0⟩ | ⟨B, bc0, bc1, hB1, hB2, _, h20_B, hbx1, hbx2, hby1, hby2, hbnorm, hm0, hm1⟩
            · rw [h20_0, hx31_nat] at hskip
              have h0nat : (0#64 : BitVec 64).toNat = 0 := rfl
              rw [h0nat] at hskip
              omega
            · have hx20_nat : (s19.getReg .x20).toNat = 2 ^ 64 - B.toNat := by
                rw [h20_B]; exact ofInt_neg_norm_toNat (by omega) hB2
              rw [hx20_nat, hx31_nat] at hskip
              have hB_le : B ≤ targetNorm := by omega
              right
              exact ⟨B, bc0, bc1, hB1, hB2, fun _ => hB_le, h20_B, hbx1, hbx2, hby1, hby2, hbnorm, hm0, hm1⟩
          · have hdec_eq : decide (targetIdx < t + 1) = decide (targetIdx < t) := by
              by_cases hlt : targetIdx < t
              · simp [hlt, show targetIdx < t + 1 by omega]
              · simp [hlt, show ¬ targetIdx < t + 1 by omega]
            rw [hdec_eq]; exact hbest_19
        have hbest_20 : BestInv outBase ux vx uy vy s20 (decide (targetIdx < t + 1)) targetNorm :=
          hbest_19_next.preserve_regs (by rw [hs20_eq, getReg_setPC])
            (by rw [hs20_eq, getMem_setPC]) (by rw [hs20_eq, getMem_setPC])
        obtain ⟨sf, hrf, hlt_f, heq_f⟩ := loop_tail htarget ht s20
          (by rw [hs20_eq, pc_setPC, hpc19]; decide)
          (by rw [hs20_eq, getReg_setPC, ha0_19])
          (by rw [hs20_eq, getReg_setPC, ha1_19])
          (by rw [hs20_eq, getReg_setPC, hux_19])
          (by rw [hs20_eq, getReg_setPC, hvx_19])
          (by rw [hs20_eq, getReg_setPC, huy_19])
          (by rw [hs20_eq, getReg_setPC, hvy_19])
          (fun h => by rw [hs20_eq, getReg_setPC, hx5_19]; exact ht0_last_5 h)
          hbest_20
        exact ⟨sf, (hr_to20.thenDo hrf).mono (by decide), hlt_f, heq_f⟩
      · -- Branch NOT taken: update best and store (tx, ty)
        have hlt_u : (s19.getReg .x20).toNat < (s19.getReg .x31).toNat := Nat.lt_of_not_ge hskip
        have hs20_eq : s20 = s19.setPC (s19.pc + 4) := exec_bgeu_false s19 .x20 .x31 _ hlt_u
        have hpc20 : s20.pc = 0x1054#64 := by rw [hs20_eq, pc_setPC, hpc19]; decide
        have hn_pos : 0 < n := by
          by_contra hle
          have hn0 : n = 0 := by omega
          rw [hx31_19, hn0, neg_zero, ofInt_zero_toNat] at hlt_u
          omega
        have hn_bound : decide (targetIdx < t + 1) = true → n ≤ targetNorm := by
          intro htrue
          have hlt_t1 : targetIdx < t + 1 := of_decide_eq_true htrue
          by_cases heq_t : t = targetIdx
          · exact le_of_eq (htarget_hit heq_t).2.2.2.2.2
          · have hlt_t : targetIdx < t := by omega
            have hdec_t : decide (targetIdx < t) = true := decide_eq_true hlt_t
            rw [hdec_t] at hbest_19
            rcases hbest_19 with ⟨hf, _⟩ | ⟨B, _, _, hB1, hB2, hB_le, h20_B, _⟩
            · simp at hf
            · have hx20_nat : (s19.getReg .x20).toNat = 2 ^ 64 - B.toNat := by
                rw [h20_B]; exact ofInt_neg_norm_toNat (by omega) hB2
              have hx31_nat : (s19.getReg .x31).toNat = 2 ^ 64 - n.toNat := by
                rw [hx31_19]; exact ofInt_neg_norm_toNat (by omega) hn_hi
              rw [hx20_nat, hx31_nat] at hlt_u
              have hB_t := hB_le rfl
              omega
        -- Step 21: addi x20, x31, 0 (1 cyc)
        set s21 := execInstrBr s20 (.ADDI .x20 .x31 0#12) with hs21
        have hr21 : GuardedRunsLE regions image s20 s21 1 :=
          GuardedRunsLE.ordinary (fetch_21 s20 hpc20) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs21])
        have hpc21 : s21.pc = 0x1058#64 := by simp [hs21, execInstrBr, hpc20, pc_setPC, pc_setReg]
        have hx20_21 : s21.getReg .x20 = BitVec.ofInt 64 (-n) := by
          have hx31_20 : s20.getReg .x31 = BitVec.ofInt 64 (-n) := by rw [hs20_eq, getReg_setPC, hx31_19]
          simp [hs21, execInstrBr, getReg_setPC, getReg_setReg_eq, hx31_20, show signExtend12 0#12 = 0#64 by decide]
        have ha1_21 : s21.getReg .x11 = outBase := by
          simp [hs21, execInstrBr, getReg_setPC, getReg_setReg_ne, hs20_eq, ha1_19]
        have hx29_21 : s21.getReg .x29 = BitVec.ofInt 64 tx := by
          simp [hs21, execInstrBr, getReg_setPC, getReg_setReg_ne, hs20_eq, hx29_19]
        have hx30_21 : s21.getReg .x30 = BitVec.ofInt 64 ty := by
          simp [hs21, execInstrBr, getReg_setPC, getReg_setReg_ne, hs20_eq, hx30_19]
        -- Step 22: sd x29, 0(x11) (1 cyc)
        set s22 := execInstrBr s21 (.SD .x11 .x29 0#12) with hs22
        have hr22 : GuardedRunsLE regions image s21 s22 1 :=
          GuardedRunsLE.ordinary (fetch_22 s21 hpc21)
            (by simp only [instructionMemoryAllowed, memAccess, ha1_21]; exact hperm0)
            (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha1_21]
                have h0' : accessValid (outBase + signExtend12 0#12) 8 = true := hacc0
                rw [h0']; simp [hs22])
        have hpc22 : s22.pc = 0x105c#64 := by simp [hs22, execInstrBr, hpc21, pc_setPC, pc_setMem]
        have ha1_22 : s22.getReg .x11 = outBase := by simp [hs22, execInstrBr, getReg_setPC, getReg_setMem, ha1_21]
        have hx30_22 : s22.getReg .x30 = BitVec.ofInt 64 ty := by simp [hs22, execInstrBr, getReg_setPC, getReg_setMem, hx30_21]
        have hm0_22 : s22.getMem outBase = BitVec.ofInt 64 tx := by
          simp only [hs22, execInstrBr, getMem_setPC, ha1_21, hx29_21,
            show outBase + signExtend12 0#12 = outBase by simp [show signExtend12 0#12 = 0#64 by decide],
            getMem_setMem_eq]
        -- Step 23: sd x30, 8(x11) (1 cyc)
        set s23 := execInstrBr s22 (.SD .x11 .x30 8#12) with hs23
        have hr23 : GuardedRunsLE regions image s22 s23 1 :=
          GuardedRunsLE.ordinary (fetch_23 s22 hpc22)
            (by simp only [instructionMemoryAllowed, memAccess, ha1_22]; exact hperm1)
            (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha1_22]
                have h1' : accessValid (outBase + signExtend12 8#12) 8 = true := hacc1
                rw [h1']; simp [hs23])
        have hpc23 : s23.pc = 0x1060#64 := by simp [hs23, execInstrBr, hpc22, pc_setPC, pc_setMem]
        have hse8 : signExtend12 8#12 = 8#64 := by decide
        have hne_out : outBase ≠ outBase + 8#64 := by bv_omega
        have hm0_23 : s23.getMem outBase = BitVec.ofInt 64 tx := by
          simp only [hs23, execInstrBr, getMem_setPC, ha1_22, hse8]
          rw [getMem_setMem_ne _ _ _ _ hne_out, hm0_22]
        have hm1_23 : s23.getMem (outBase + 8) = BitVec.ofInt 64 ty := by
          simp only [hs23, execInstrBr, getMem_setPC, ha1_22, hx30_22, hse8]
          exact getMem_setMem_eq _ (outBase + 8#64) _
        have hx20_23 : s23.getReg .x20 = BitVec.ofInt 64 (-n) := by
          simp [hs23, hs22, execInstrBr, getReg_setPC, getReg_setMem, hx20_21]
        have hbest_23 : BestInv outBase ux vx uy vy s23 (decide (targetIdx < t + 1)) targetNorm := by
          right
          exact ⟨n, c0, c1, hn_pos, hn_hi, hn_bound, hx20_23, htx_b.1, htx_b.2, hty_b.1, hty_b.2, rfl, hm0_23, hm1_23⟩
        obtain ⟨sf, hrf, hlt_f, heq_f⟩ := loop_tail htarget ht s23 hpc23
          (by simp [hs23, hs22, hs21, execInstrBr, getReg_setPC, getReg_setMem, getReg_setReg_ne, hs20_eq, ha0_19])
          (by simp [hs23, hs22, execInstrBr, getReg_setPC, getReg_setMem, ha1_21])
          (by simp [hs23, hs22, hs21, execInstrBr, getReg_setPC, getReg_setMem, getReg_setReg_ne, hs20_eq, hux_19])
          (by simp [hs23, hs22, hs21, execInstrBr, getReg_setPC, getReg_setMem, getReg_setReg_ne, hs20_eq, hvx_19])
          (by simp [hs23, hs22, hs21, execInstrBr, getReg_setPC, getReg_setMem, getReg_setReg_ne, hs20_eq, huy_19])
          (by simp [hs23, hs22, hs21, execInstrBr, getReg_setPC, getReg_setMem, getReg_setReg_ne, hs20_eq, hvy_19])
          (fun h => by simp [hs23, hs22, hs21, execInstrBr, getReg_setPC, getReg_setMem, getReg_setReg_ne, hs20_eq, hx5_19]; exact ht0_last_5 h)
          hbest_23
        exact ⟨sf, (((hr_to20.thenDo hr21).thenDo hr22).thenDo hr23).thenDo hrf, hlt_f, heq_f⟩

/-- Induction over `m ≤ numIters` iterations of the enumeration loop. -/
private theorem loop_run {regions : MemoryRegions} {outBase : BitVec 64}
    {ux vx uy vy targetNorm : Int} {targetIdx : Nat}
    (htarget : targetIdx < numIters)
    (hux_b : |ux| < (2 : Int) ^ 17) (hvx_b : |vx| < (2 : Int) ^ 17)
    (huy_b : |uy| < (2 : Int) ^ 17) (hvy_b : |vy| < (2 : Int) ^ 17)
    (htarget_hit :
      let c0 : Int := ((iterA0 targetIdx).toNat / 2 ^ 32 : Nat)
      let c1 : Int := ((iterA0 targetIdx).truncate 32).toInt / 2 ^ 10
      let tx := c0 * ux + c1 * vx
      let ty := c0 * uy + c1 * vy
      (-(2 : Int) ^ 31 ≤ tx) ∧ tx < (2 : Int) ^ 31 ∧
      (-(2 : Int) ^ 31 ≤ ty) ∧ ty < (2 : Int) ^ 31 ∧
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = targetNorm)
    (hacc0 : accessValid (outBase + signExtend12 0) 8 = true)
    (hacc1 : accessValid (outBase + signExtend12 8) 8 = true)
    (hperm0 : regions.permits image (outBase + signExtend12 0).toNat 8 true = true)
    (hperm1 : regions.permits image (outBase + signExtend12 8).toNat 8 true = true)
    (s0 : State) (hinv0 : LoopInv outBase ux vx uy vy targetIdx targetNorm 0 s0) :
    ∀ m : Nat, m ≤ numIters →
      ∃ sm, GuardedRunsLE regions image s0 sm (28 * m) ∧
        (m < numIters → LoopInv outBase ux vx uy vy targetIdx targetNorm m sm) ∧
        (m = numIters → sm.pc = 0x1068#64 ∧ sm.getReg .x10 = 0#64 ∧ sm.getReg .x5 = 1#64 ∧
          BestInv outBase ux vx uy vy sm true targetNorm) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨s0, GuardedRunsLE.zero regions image s0, fun _ => hinv0, fun h => by unfold numIters at h; omega⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < numIters := by omega
    obtain ⟨sm, hrm, hinv_m, _⟩ := ih (by omega)
    obtain ⟨sm1, hr_step, hlt_next, heq_next⟩ := loop_step htarget hm_lt hux_b hvx_b huy_b hvy_b
      (fun h => by subst h; exact htarget_hit) hacc0 hacc1 hperm0 hperm1 sm (hinv_m hm_lt)
    refine ⟨sm1, ?_, hlt_next, heq_next⟩
    have hcyc : 28 * m + 28 = 28 * (m + 1) := by omega
    rw [← hcyc]
    exact hrm.thenDo hr_step

/-! ## Top-level entry points for `k = 1` and `k = 2` -/

private theorem init_loads {p k : Nat} (basis : Basis k)
    (hperm0 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 8) 8 false = true)
    (hperm1 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 16) 8 false = true)
    (hperm2 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 24) 8 false = true)
    (hperm3 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 32) 8 false = true)
    (ux vx uy vy : Int)
    (hm0 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 ux)
    (hm1 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 vx)
    (hm2 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 uy)
    (hm3 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 vy)
    (targetIdx : Nat) (targetNorm : Int) :
    let regions := dimensionRegions p k image spaceVal gammaNum gammaDen
    let s0 := riscvDimensionInitial p image basis spaceVal gammaNum gammaDen
    let outBase := BitVec.ofNat 64 regions.output.1
    ∃ s4, GuardedRunsLE regions image s0 s4 4 ∧
      LoopInv outBase ux vx uy vy targetIdx targetNorm 0 s4 := by
  intro regions s0 outBase
  have hpc0 : s0.pc = 0x1000#64 := rfl
  have ha0_0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have ha1_0 : s0.getReg .x11 = outBase := rfl
  have hx20_0 : s0.getReg .x20 = 0#64 := rfl
  have haddr0 : BitVec.ofNat 64 DIMENSION_INPUT_BASE + signExtend12 8#12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by decide
  have haddr1 : BitVec.ofNat 64 DIMENSION_INPUT_BASE + signExtend12 16#12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16) := by decide
  have haddr2 : BitVec.ofNat 64 DIMENSION_INPUT_BASE + signExtend12 24#12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24) := by decide
  have haddr3 : BitVec.ofNat 64 DIMENSION_INPUT_BASE + signExtend12 32#12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32) := by decide
  have hacc0 : accessValid (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) 8 = true := by decide
  have hacc1 : accessValid (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) 8 = true := by decide
  have hacc2 : accessValid (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) 8 = true := by decide
  have hacc3 : accessValid (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) 8 = true := by decide
  have hnat0 : (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)).toNat = DIMENSION_INPUT_BASE + 8 := by decide
  have hnat1 : (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)).toNat = DIMENSION_INPUT_BASE + 16 := by decide
  have hnat2 : (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)).toNat = DIMENSION_INPUT_BASE + 24 := by decide
  have hnat3 : (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)).toNat = DIMENSION_INPUT_BASE + 32 := by decide
  -- Step 0: ld x8, 8(x10)
  set s1 := execInstrBr s0 (.LD .x8 .x10 8#12) with hs1
  have hr1 : GuardedRunsLE regions image s0 s1 1 :=
    GuardedRunsLE.ordinary (fetch_0 s0 hpc0)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_0, haddr0, hnat0]; exact hperm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_0, haddr0, hacc0, ite_true, hs1])
  have hpc1 : s1.pc = 0x1004#64 := by simp [hs1, execInstrBr, hpc0, pc_setPC, pc_setReg]
  have ha0_1 : s1.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, ha0_0]
  have hux_1 : s1.getReg .x8 = BitVec.ofInt 64 ux := by
    simp only [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_0, haddr0, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm0
  -- Step 1: ld x9, 16(x10)
  set s2 := execInstrBr s1 (.LD .x9 .x10 16#12) with hs2
  have hr2 : GuardedRunsLE regions image s1 s2 1 :=
    GuardedRunsLE.ordinary (fetch_1 s1 hpc1)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_1, haddr1, hnat1]; exact hperm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_1, haddr1, hacc1, ite_true, hs2])
  have hpc2 : s2.pc = 0x1008#64 := by simp [hs2, execInstrBr, hpc1, pc_setPC, pc_setReg]
  have ha0_2 : s2.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [hs2, execInstrBr, getReg_setPC, getReg_setReg_ne, ha0_1]
  have hvx_2 : s2.getReg .x9 = BitVec.ofInt 64 vx := by
    simp only [hs2, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_1, haddr1, hs1, getMem_setPC, getMem_setReg, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm1
  -- Step 2: ld x18, 24(x10)
  set s3 := execInstrBr s2 (.LD .x18 .x10 24#12) with hs3
  have hr3 : GuardedRunsLE regions image s2 s3 1 :=
    GuardedRunsLE.ordinary (fetch_2 s2 hpc2)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_2, haddr2, hnat2]; exact hperm2)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_2, haddr2, hacc2, ite_true, hs3])
  have hpc3 : s3.pc = 0x100c#64 := by simp [hs3, execInstrBr, hpc2, pc_setPC, pc_setReg]
  have ha0_3 : s3.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [hs3, execInstrBr, getReg_setPC, getReg_setReg_ne, ha0_2]
  have huy_3 : s3.getReg .x18 = BitVec.ofInt 64 uy := by
    simp only [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_2, haddr2, hs2, hs1, getMem_setPC, getMem_setReg, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm2
  -- Step 3: ld x19, 32(x10)
  set s4 := execInstrBr s3 (.LD .x19 .x10 32#12) with hs4
  have hr4 : GuardedRunsLE regions image s3 s4 1 :=
    GuardedRunsLE.ordinary (fetch_3 s3 hpc3)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_3, haddr3, hnat3]; exact hperm3)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_3, haddr3, hacc3, ite_true, hs4])
  refine ⟨s4, ((hr1.thenDo hr2).thenDo hr3).thenDo hr4, ?_⟩
  refine ⟨by simp [hs4, execInstrBr, hpc3, pc_setPC, pc_setReg],
          by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, ha0_3, iterA0_zero],
          by simp [hs4, hs3, hs2, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, ha1_0],
          by simp [hs4, hs3, hs2, execInstrBr, getReg_setPC, getReg_setReg_ne, hux_1],
          by simp [hs4, hs3, execInstrBr, getReg_setPC, getReg_setReg_ne, hvx_2],
          by simp [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, huy_3],
          by simp only [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_3, haddr3, hs3, hs2, hs1, getMem_setPC, getMem_setReg, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm3,
          ?_⟩
  left
  refine ⟨by simp, by simp [hs4, hs3, hs2, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne, hx20_0]⟩

theorem run_k1 {p : Nat} (hkp : 1 ≤ p) (hpn : p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p 1 image spaceVal gammaNum gammaDen
    let result := execute image cycleVal
      (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen) (some regions)
    result.exit = .success ∧ result.cycles ≤ cycleVal ∧
      HermiteShortVector gammaNum gammaDen basis
        (riscvDimensionOutput p 1 gammaNum gammaDen result.state) := by
  have hperm0 : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 8) 8 false = true := by
    interval_cases p <;> decide
  have hperm1 : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 16) 8 false = true := by
    interval_cases p <;> decide
  have hperm2 : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 24) 8 false = true := by
    interval_cases p <;> decide
  have hperm3 : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 32) 8 false = true := by
    interval_cases p <;> decide
  have houtBase_eq : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).output.1 = 0x200010 := by
    interval_cases p <;> decide
  have hsd0_perm : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image
      ((BitVec.ofNat 64 (dimensionRegions p 1 image spaceVal gammaNum gammaDen).output.1) + signExtend12 0).toNat 8 true = true := by
    interval_cases p <;> decide
  have hsd1_perm : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image
      ((BitVec.ofNat 64 (dimensionRegions p 1 image spaceVal gammaNum gammaDen).output.1) + signExtend12 8).toNat 8 true = true := by
    interval_cases p <;> decide
  have hsd0_acc : accessValid ((BitVec.ofNat 64 (dimensionRegions p 1 image spaceVal gammaNum gammaDen).output.1) + signExtend12 0) 8 = true := by
    rw [houtBase_eq]; decide
  have hsd1_acc : accessValid ((BitVec.ofNat 64 (dimensionRegions p 1 image spaceVal gammaNum gammaDen).output.1) + signExtend12 8) 8 = true := by
    rw [houtBase_eq]; decide
  have hout_ge : riscvDimensionOutputBase p 1 = 0x200010 := by
    interval_cases p <;> decide
  set ux := basis 0 0
  have hux_ne : ux ≠ 0 := by
    have hdet := input.1
    rw [Matrix.det_fin_one] at hdet
    exact hdet
  have hux_b : |ux| < (2 : Int) ^ 17 := by
    have hb : (basis 0 0).natAbs < 2 ^ riscvDimensionEntryBits p := input.2 0 0
    have hbits : riscvDimensionEntryBits p ≤ 17 := by interval_cases p <;> decide
    have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) hbits
    have hnat : ux.natAbs < 2 ^ 17 := lt_of_lt_of_le hb hpow
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnat
  have hm0 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 ux := by
    simpa [ux] using initial_entry image basis hkp hpn 0 0
  have hm1 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 0 :=
    initial_zero_ge_outputBase image rfl basis _ (by rw [hout_ge]; decide)
  have hm2 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 0 :=
    initial_zero_ge_outputBase image rfl basis _ (by rw [hout_ge]; decide)
  have hm3 : (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 0 :=
    initial_zero_ge_outputBase image rfl basis _ (by rw [hout_ge]; decide)
  obtain ⟨tidx, htidx, ht_c0, ht_c1⟩ := exists_targetIdx (c0 := 1) (c1 := 0)
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨s4, hr_init, hinv0⟩ := init_loads basis hperm0 hperm1 hperm2 hperm3 ux 0 0 0 hm0 hm1 hm2 hm3 tidx (ux * ux)
  have htarget_hit :
      let c0 : Int := ((iterA0 tidx).toNat / 2 ^ 32 : Nat)
      let c1 : Int := ((iterA0 tidx).truncate 32).toInt / 2 ^ 10
      let tx := c0 * ux + c1 * 0
      let ty := c0 * 0 + c1 * 0
      (-(2 : Int) ^ 31 ≤ tx) ∧ tx < (2 : Int) ^ 31 ∧
      (-(2 : Int) ^ 31 ≤ ty) ∧ ty < (2 : Int) ^ 31 ∧
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = ux * ux := by
    dsimp only
    rw [ht_c0, ht_c1]
    have h1 := abs_lt.mp hux_b
    refine ⟨by omega, by omega, by decide, by decide, ?_, by ring⟩
    have : 0 < ux * ux := mul_self_pos.mpr hux_ne
    linarith
  obtain ⟨sf, hr_loop, _, hdone⟩ := loop_run htidx hux_b (by decide) (by decide) (by decide)
    htarget_hit hsd0_acc hsd1_acc hsd0_perm hsd1_perm s4 hinv0 numIters le_rfl
  obtain ⟨hpc_f, ha0_f, ht0_f, hbest_f⟩ := hdone rfl
  have hr_all : GuardedRunsLE (dimensionRegions p 1 image spaceVal gammaNum gammaDen) image
      (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen) sf (cycleVal - 1) := by
    have hsum : 4 + 28 * numIters = cycleVal - 1 := by decide
    rw [← hsum]
    exact hr_init.thenDo hr_loop
  obtain ⟨cycles, hcyc_le, hexec⟩ := hr_all.halt_success (fetch_26 sf hpc_f) ht0_f ha0_f
  have hcyc_eq : cycleVal - 1 + 1 = cycleVal := by decide
  rw [hcyc_eq] at hcyc_le hexec
  dsimp only
  rw [hexec]
  refine ⟨rfl, hcyc_le, ?_⟩
  rcases hbest_f with ⟨hf, _⟩ | ⟨B, bc0, bc1, hB1, _, hB_le, _, hwx1, hwx2, _, _, hnorm, hm_out0, _⟩
  · simp at hf
  · have hB_t := hB_le rfl
    have hwx_eq : bc0 * ux + bc1 * 0 = bc0 * ux := by ring
    have hwy_eq : bc0 * 0 + bc1 * 0 = 0 := by ring
    rw [hwx_eq, hwy_eq] at hnorm
    rw [hwx_eq] at hwx1 hwx2 hm_out0
    have hbc0_ne : bc0 ≠ 0 := by
      intro h0; rw [h0] at hnorm; simp at hnorm; omega
    have hlimbs : outputLimbs p gammaNum gammaDen = 1 := by interval_cases p <;> decide
    have hout_val : riscvDimensionOutput p 1 gammaNum gammaDen sf = fun _ => bc0 * ux := by
      funext i
      fin_cases i
      unfold riscvDimensionOutput
      rw [hlimbs]
      simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, hout_ge]
      change decodeSigned 1 (fun _ => sf.getMem (BitVec.ofNat 64 0x200010)) = bc0 * ux
      rw [← houtBase_eq, hm_out0]
      exact decodeSigned_signedLimb (limbs := 1) (by decide) (bc0 * ux) (by omega) (by omega)
    rw [hout_val]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      exact mul_ne_zero hbc0_ne hux_ne this
    · refine ⟨fun _ => bc0, fun i => ?_⟩
      fin_cases i
      simp [ux, Fin.sum_univ_one, mul_comm]
    · unfold HermiteLengthBound
      have hsq : squaredNorm (fun _ : Fin 1 => bc0 * ux) = B := by
        simp [squaredNorm, Fin.sum_univ_one]
        linarith
      rw [hsq, Matrix.det_fin_one]
      have hB_le_ux : B ≤ ux * ux := hB_t
      have hsqrt_le : Real.sqrt (B : ℝ) ≤ |(ux : ℝ)| := by
        rw [Real.sqrt_le_iff]
        refine ⟨abs_nonneg _, ?_⟩
        rw [sq_abs, sq]
        exact_mod_cast hB_le_ux
      have hgamma_ge1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        unfold gammaNum gammaDen; norm_num
      have hpow1 : |(ux : ℝ)| ^ ((1 : ℝ)⁻¹) = |(ux : ℝ)| := by simp
      rw [Nat.cast_one, hpow1]
      nlinarith [abs_nonneg (ux : ℝ)]

theorem run_k2 (basis : Basis 2)
    (input : RiscvDimensionInput 2 basis) :
    let regions := dimensionRegions 2 2 image spaceVal gammaNum gammaDen
    let result := execute image cycleVal
      (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen) (some regions)
    result.exit = .success ∧ result.cycles ≤ cycleVal ∧
      HermiteShortVector gammaNum gammaDen basis
        (riscvDimensionOutput 2 2 gammaNum gammaDen result.state) := by
  have hperm0 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 8) 8 false = true := by decide
  have hperm1 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 16) 8 false = true := by decide
  have hperm2 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 24) 8 false = true := by decide
  have hperm3 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 32) 8 false = true := by decide
  have houtBase_eq : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1 = 0x200028 := by decide
  have hsd0_perm : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      ((BitVec.ofNat 64 (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1) + signExtend12 0).toNat 8 true = true := by decide
  have hsd1_perm : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      ((BitVec.ofNat 64 (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1) + signExtend12 8).toNat 8 true = true := by decide
  have hsd0_acc : accessValid ((BitVec.ofNat 64 (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1) + signExtend12 0) 8 = true := by decide
  have hsd1_acc : accessValid ((BitVec.ofNat 64 (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1) + signExtend12 8) 8 = true := by decide
  have hbound : ∀ i j : Fin 2, |basis i j| < (2 : Int) ^ 17 := by
    intro i j
    have hb : (basis i j).natAbs < 2 ^ riscvDimensionEntryBits 2 := input.2 i j
    have hbits : riscvDimensionEntryBits 2 = 17 := by decide
    rw [hbits] at hb
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hb
  obtain ⟨tc0, tc1, htc0_lo, htc0_hi, htc1_lo, htc1_hi, htne, hwx_lo, hwx_hi, hwy_lo, hwy_hi, hwn_pos, hwherm⟩ :=
    exists_short_combination basis input.1 hbound
  obtain ⟨tidx, htidx, ht_c0, ht_c1⟩ := exists_targetIdx htc0_lo htc0_hi htc1_lo htc1_hi htne
  set ux := basis 0 0
  set vx := basis 0 1
  set uy := basis 1 0
  set vy := basis 1 1
  have hm0 : (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 ux := by
    simpa [ux] using initial_entry image basis (by decide) (by decide) 0 0
  have hm1 : (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 vx := by
    simpa [vx] using initial_entry image basis (by decide) (by decide) 0 1
  have hm2 : (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 uy := by
    simpa [uy] using initial_entry image basis (by decide) (by decide) 1 0
  have hm3 : (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 vy := by
    simpa [vy] using initial_entry image basis (by decide) (by decide) 1 1
  set w := linComb basis tc0 tc1
  obtain ⟨s4, hr_init, hinv0⟩ := init_loads basis hperm0 hperm1 hperm2 hperm3 ux vx uy vy hm0 hm1 hm2 hm3 tidx w.norm
  have htarget_hit :
      let c0 : Int := ((iterA0 tidx).toNat / 2 ^ 32 : Nat)
      let c1 : Int := ((iterA0 tidx).truncate 32).toInt / 2 ^ 10
      let tx := c0 * ux + c1 * vx
      let ty := c0 * uy + c1 * vy
      (-(2 : Int) ^ 31 ≤ tx) ∧ tx < (2 : Int) ^ 31 ∧
      (-(2 : Int) ^ 31 ≤ ty) ∧ ty < (2 : Int) ^ 31 ∧
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = w.norm := by
    dsimp only
    rw [ht_c0, ht_c1]
    dsimp only [w, linComb, Vec2.norm, ux, vx, uy, vy] at hwx_lo hwx_hi hwy_lo hwy_hi hwn_pos ⊢
    exact ⟨by omega, by omega, by omega, by omega, hwn_pos, rfl⟩
  obtain ⟨sf, hr_loop, _, hdone⟩ := loop_run htidx (hbound 0 0) (hbound 0 1) (hbound 1 0) (hbound 1 1)
    htarget_hit hsd0_acc hsd1_acc hsd0_perm hsd1_perm s4 hinv0 numIters le_rfl
  obtain ⟨hpc_f, ha0_f, ht0_f, hbest_f⟩ := hdone rfl
  have hr_all : GuardedRunsLE (dimensionRegions 2 2 image spaceVal gammaNum gammaDen) image
      (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen) sf (cycleVal - 1) := by
    have hsum : 4 + 28 * numIters = cycleVal - 1 := by decide
    rw [← hsum]
    exact hr_init.thenDo hr_loop
  obtain ⟨cycles, hcyc_le, hexec⟩ := hr_all.halt_success (fetch_26 sf hpc_f) ht0_f ha0_f
  have hcyc_eq : cycleVal - 1 + 1 = cycleVal := by decide
  rw [hcyc_eq] at hcyc_le hexec
  dsimp only
  rw [hexec]
  refine ⟨rfl, hcyc_le, ?_⟩
  rcases hbest_f with ⟨hf, _⟩ | ⟨B, bc0, bc1, hB1, _, hB_le, _, hwx1, hwx2, hwy1, hwy2, hnorm, hm_out0, hm_out1⟩
  · simp at hf
  · set wf := linComb basis bc0 bc1
    have hB_t : B ≤ w.norm := hB_le rfl
    have hwf_norm : wf.norm = B := hnorm
    have hwf_herm : 3 * wf.norm ^ 2 ≤ 4 * basis.det ^ 2 := by
      have hsq : B ^ 2 ≤ w.norm ^ 2 := pow_le_pow_left₀ (by omega) hB_t 2
      rw [hwf_norm]; linarith
    have hout_val : riscvDimensionOutput 2 2 gammaNum gammaDen sf = wf.toVector := by
      have hwfx1 : -(2 : Int) ^ 31 ≤ wf.x := hwx1
      have hwfx2 : wf.x < (2 : Int) ^ 31 := hwx2
      have hwfy1 : -(2 : Int) ^ 31 ≤ wf.y := hwy1
      have hwfy2 : wf.y < (2 : Int) ^ 31 := hwy2
      funext i
      fin_cases i
      · change decodeSigned 1 (fun _ => sf.getMem (BitVec.ofNat 64 0x200028)) = wf.x
        rw [← houtBase_eq, hm_out0]
        exact decodeSigned_signedLimb (limbs := 1) (by decide) wf.x (by omega) (by omega)
      · change decodeSigned 1 (fun _ => sf.getMem (BitVec.ofNat 64 0x200030)) = wf.y
        have haddr8 : BitVec.ofNat 64 0x200030 = BitVec.ofNat 64 (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1 + 8 := by
          rw [houtBase_eq]; decide
        rw [haddr8, hm_out1]
        exact decodeSigned_signedLimb (limbs := 1) (by decide) wf.y (by omega) (by omega)
    rw [hout_val]
    exact short_of_norm_bound (by omega) (inLattice_linComb basis bc0 bc1) hwf_herm

end HermiteSVP.Enum27

