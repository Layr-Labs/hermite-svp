import Submission.Input
import Submission.Existence

namespace HermiteSVP.Enum23

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-! ## 23-instruction outputBase-step bounded RV64IM SVP image (`S = 3296`) -/

def image : Image := {
  code := [
    BitVec.ofNat 32 8729603,     -- 0  (0x1000): ld x8, 8(x10)
    BitVec.ofNat 32 17118339,    -- 1  (0x1004): ld x9, 16(x10)
    BitVec.ofNat 32 25508099,    -- 2  (0x1008): ld x18, 24(x10)
    BitVec.ofNat 32 33896835,    -- 3  (0x100c): ld x19, 32(x10)
    BitVec.ofNat 32 53826323,    -- 4  (0x1010): srli x6, x10, 51
    BitVec.ofNat 32 1096110747,  -- 5  (0x1014): sraiw x5, x10, 21
    BitVec.ofNat 32 42140595,    -- 6  (0x1018): mul x7, x6, x8
    BitVec.ofNat 32 43159091,    -- 7  (0x101c): mul x28, x5, x9
    BitVec.ofNat 32 29593267,    -- 8  (0x1020): add x29, x7, x28
    BitVec.ofNat 32 52626355,    -- 9  (0x1024): mul x7, x6, x18
    BitVec.ofNat 32 53644851,    -- 10 (0x1028): mul x28, x5, x19
    BitVec.ofNat 32 29593395,    -- 11 (0x102c): add x30, x7, x28
    BitVec.ofNat 32 64914355,    -- 12 (0x1030): mul x7, x29, x29
    BitVec.ofNat 32 65998387,    -- 13 (0x1034): mul x28, x30, x30
    BitVec.ofNat 32 29593523,    -- 14 (0x1038): add x31, x7, x28
    BitVec.ofNat 32 1106251699,  -- 15 (0x103c): sub x31, x0, x31
    BitVec.ofNat 32 33192035,    -- 16 (0x1040): bgeu x20, x31, +16 (-> 0x1050)
    BitVec.ofNat 32 1018387,     -- 17 (0x1044): addi x20, x31, 0
    BitVec.ofNat 32 30781475,    -- 18 (0x1048): sd x29, 0(x11)
    BitVec.ofNat 32 31831075,    -- 19 (0x104c): sd x30, 8(x11)
    BitVec.ofNat 32 1085605171,  -- 20 (0x1050): sub x10, x10, x11
    BitVec.ofNat 32 4194639587,  -- 21 (0x1054): bne x10, x0, -68 (-> 0x1010)
    BitVec.ofNat 32 115          -- 22 (0x1058): ecall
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
    (hidx : idx < 23)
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
    fetch image s = some (.base (.SRLI .x6 .x10 51#6)) := fetch_of_code s 4 _ h (by decide) rfl
private theorem fetch_5 (s : State) (h : s.pc = 0x1014#64) :
    fetch image s = some (.sraiw .x5 .x10 21#5) := fetch_of_code s 5 _ h (by decide) rfl
private theorem fetch_6 (s : State) (h : s.pc = 0x1018#64) :
    fetch image s = some (.base (.MUL .x7 .x6 .x8)) := fetch_of_code s 6 _ h (by decide) rfl
private theorem fetch_7 (s : State) (h : s.pc = 0x101c#64) :
    fetch image s = some (.base (.MUL .x28 .x5 .x9)) := fetch_of_code s 7 _ h (by decide) rfl
private theorem fetch_8 (s : State) (h : s.pc = 0x1020#64) :
    fetch image s = some (.base (.ADD .x29 .x7 .x28)) := fetch_of_code s 8 _ h (by decide) rfl
private theorem fetch_9 (s : State) (h : s.pc = 0x1024#64) :
    fetch image s = some (.base (.MUL .x7 .x6 .x18)) := fetch_of_code s 9 _ h (by decide) rfl
private theorem fetch_10 (s : State) (h : s.pc = 0x1028#64) :
    fetch image s = some (.base (.MUL .x28 .x5 .x19)) := fetch_of_code s 10 _ h (by decide) rfl
private theorem fetch_11 (s : State) (h : s.pc = 0x102c#64) :
    fetch image s = some (.base (.ADD .x30 .x7 .x28)) := fetch_of_code s 11 _ h (by decide) rfl
private theorem fetch_12 (s : State) (h : s.pc = 0x1030#64) :
    fetch image s = some (.base (.MUL .x7 .x29 .x29)) := fetch_of_code s 12 _ h (by decide) rfl
private theorem fetch_13 (s : State) (h : s.pc = 0x1034#64) :
    fetch image s = some (.base (.MUL .x28 .x30 .x30)) := fetch_of_code s 13 _ h (by decide) rfl
private theorem fetch_14 (s : State) (h : s.pc = 0x1038#64) :
    fetch image s = some (.base (.ADD .x31 .x7 .x28)) := fetch_of_code s 14 _ h (by decide) rfl
private theorem fetch_15 (s : State) (h : s.pc = 0x103c#64) :
    fetch image s = some (.base (.SUB .x31 .x0 .x31)) := fetch_of_code s 15 _ h (by decide) rfl
private theorem fetch_16 (s : State) (h : s.pc = 0x1040#64) :
    fetch image s = some (.base (.BGEU .x20 .x31 (BitVec.ofInt 13 16))) := fetch_of_code s 16 _ h (by decide) rfl
private theorem fetch_17 (s : State) (h : s.pc = 0x1044#64) :
    fetch image s = some (.base (.ADDI .x20 .x31 0#12)) := fetch_of_code s 17 _ h (by decide) rfl
private theorem fetch_18 (s : State) (h : s.pc = 0x1048#64) :
    fetch image s = some (.base (.SD .x11 .x29 0#12)) := fetch_of_code s 18 _ h (by decide) rfl
private theorem fetch_19 (s : State) (h : s.pc = 0x104c#64) :
    fetch image s = some (.base (.SD .x11 .x30 8#12)) := fetch_of_code s 19 _ h (by decide) rfl
private theorem fetch_20 (s : State) (h : s.pc = 0x1050#64) :
    fetch image s = some (.base (.SUB .x10 .x10 .x11)) := fetch_of_code s 20 _ h (by decide) rfl
private theorem fetch_21 (s : State) (h : s.pc = 0x1054#64) :
    fetch image s = some (.base (.BNE .x10 .x0 (BitVec.ofInt 13 (-68)))) := fetch_of_code s 21 _ h (by decide) rfl
private theorem fetch_22 (s : State) (h : s.pc = 0x1058#64) :
    fetch image s = some (.base .ECALL) := fetch_of_code s 22 _ h (by decide) rfl

/-! ## Modular `outputBase`-step counter `iterA0` -/

def iterA0 (step : Nat) (t : Nat) : BitVec 64 :=
  BitVec.ofNat 64 DIMENSION_INPUT_BASE - BitVec.ofNat 64 (step * t)

private theorem iterA0_zero (step : Nat) :
    iterA0 step 0 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
  unfold iterA0; simp

private theorem iterA0_step (step t : Nat) :
    iterA0 step t - BitVec.ofNat 64 step = iterA0 step (t + 1) := by
  unfold iterA0
  have hmul : BitVec.ofNat 64 (step * (t + 1)) = BitVec.ofNat 64 (step * t) + BitVec.ofNat 64 step := by
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rw [hmul]
  bv_omega

private theorem iterA0_k1_N : iterA0 0x200010 numItersK1 = 0#64 := by decide
private theorem iterA0_k2_N : iterA0 0x200028 numItersK2 = 0#64 := by decide
private theorem iterA0_k1_pred : iterA0 0x200010 (numItersK1 - 1) = BitVec.ofNat 64 0x200010 := by decide
private theorem iterA0_k2_pred : iterA0 0x200028 (numItersK2 - 1) = BitVec.ofNat 64 0x200028 := by decide

private theorem sraiw21_k1_last :
    (((BitVec.ofNat 64 0x200010).truncate 32).sshiftRight 21).signExtend 64 = 1#64 := by decide
private theorem sraiw21_k2_last :
    (((BitVec.ofNat 64 0x200028).truncate 32).sshiftRight 21).signExtend 64 = 1#64 := by decide

private theorem iterA0_k1_ne_zero {t : Nat} (ht : t < numItersK1) : iterA0 0x200010 t ≠ 0#64 := by
  intro heq
  have h0 : BitVec.ofNat 64 DIMENSION_INPUT_BASE = BitVec.ofNat 64 (0x200010 * t) := by
    unfold iterA0 at heq; bv_omega
  have hmod : (0x200010 * t) % 2 ^ 64 = DIMENSION_INPUT_BASE := by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    have hlt : DIMENSION_INPUT_BASE < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt] at this
    exact this.symm
  have hmod60 : (131073 * t) % 2 ^ 60 = 2 ^ 17 := by
    unfold DIMENSION_INPUT_BASE at hmod
    omega
  have hinv : (1150669721972899841 * 131073) % 2 ^ 60 = 1 := by norm_num
  have htarget : (1150669721972899841 * 2 ^ 17) % 2 ^ 60 = numItersK1 := by unfold numItersK1; norm_num
  have ht_mod : t % 2 ^ 60 = numItersK1 := by
    have h1 : (1150669721972899841 * ((131073 * t) % 2 ^ 60)) % 2 ^ 60 =
        (1150669721972899841 * 2 ^ 17) % 2 ^ 60 := congrArg (fun x => (1150669721972899841 * x) % 2 ^ 60) hmod60
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, htarget] at h1
    exact h1
  unfold numItersK1 at ht ht_mod
  omega

private theorem iterA0_k2_ne_zero {t : Nat} (ht : t < numItersK2) : iterA0 0x200028 t ≠ 0#64 := by
  intro heq
  have h0 : BitVec.ofNat 64 DIMENSION_INPUT_BASE = BitVec.ofNat 64 (0x200028 * t) := by
    unfold iterA0 at heq; bv_omega
  have hmod : (0x200028 * t) % 2 ^ 64 = DIMENSION_INPUT_BASE := by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    have hlt : DIMENSION_INPUT_BASE < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt] at this
    exact this.symm
  set M : Nat := 2 ^ 61
  have hM_eq : (2 : Nat) ^ 64 = 8 * M := by dsimp only [M]; norm_num
  have hmod61 : (262149 * t) % M = 2 ^ 18 := by
    have h8 : (0x200028 * t) % 2 ^ 64 = 8 * ((262149 * t) % M) := by
      rw [show 0x200028 * t = 8 * (262149 * t) by ring, hM_eq, Nat.mul_mod_mul_left]
    rw [h8] at hmod
    unfold DIMENSION_INPUT_BASE at hmod
    omega
  have hinv : (1390855680669830349 * 262149) % M = 1 := by dsimp only [M]; norm_num
  have htarget : (1390855680669830349 * 2 ^ 18) % M = numItersK2 := by dsimp only [M]; unfold numItersK2; norm_num
  have ht_mod : t % M = numItersK2 := by
    have h1 : (1390855680669830349 * ((262149 * t) % M)) % M =
        (1390855680669830349 * 2 ^ 18) % M := congrArg (fun x => (1390855680669830349 * x) % M) hmod61
    rw [htarget] at h1
    rw [← h1, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, hinv, Nat.one_mul]
  have hltM : numItersK2 < M := by dsimp only [M]; unfold numItersK2; norm_num
  have ht_ltM : t < M := lt_trans ht hltM
  rw [Nat.mod_eq_of_lt ht_ltM] at ht_mod
  omega

/-- Single-wrap coverage: any exact multiple `z = m * step` with `1 ≤ m ≤ N` and `z < 2^64`
is hit at `t = N - m < N`. -/
private theorem iterA0_of_mul {step N m : Nat}
    (hN : iterA0 step N = 0#64) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    iterA0 step (N - m) = BitVec.ofNat 64 (step * m) := by
  have hsum : (N - m) + m = N := Nat.sub_add_cancel hmN
  have heq : iterA0 step (N - m) - BitVec.ofNat 64 (step * m) = iterA0 step N := by
    unfold iterA0
    have hmul : BitVec.ofNat 64 (step * N) = BitVec.ofNat 64 (step * (N - m)) + BitVec.ofNat 64 (step * m) := by
      conv_lhs => rw [← hsum]
      rw [Nat.mul_add, BitVec.ofNat_add]
    rw [hmul]
    bv_omega
  rw [hN] at heq
  bv_omega

/-- For `k = 1`, there exists `t < numItersK1` with `c0 = 1`. -/
private theorem exists_targetIdx_k1 :
    ∃ t < numItersK1,
      (((iterA0 0x200010 t).toNat / 2 ^ 51 : Nat) : Int) = 1 := by
  -- z = 0x200010 * (2^51 / 0x200010 + 1) lies in [2^51, 2^51 + 0x200010) ⊂ [2^51, 2 * 2^51)
  set m : Nat := 2 ^ 51 / 0x200010 + 1
  have hm1 : 1 ≤ m := by decide
  have hmN : m ≤ numItersK1 := by decide
  refine ⟨numItersK1 - m, by omega, ?_⟩
  rw [iterA0_of_mul iterA0_k1_N hm1 hmN]
  decide

/-- For `k = 2`, every `(c0, c1) ≠ (0, 0)` with `0 ≤ c0 ≤ 1023` and `-1023 ≤ c1 ≤ 1023`
is hit at some `t < numItersK2` via a single-wrap multiple of `0x200028` using free bit 32 (`b ∈ {0, 1}`). -/
private theorem exists_targetIdx_k2 {c0 c1 : Int}
    (hc0_lo : 0 ≤ c0) (hc0_hi : c0 ≤ 1023)
    (hc1_lo : -1023 ≤ c1) (hc1_hi : c1 ≤ 1023)
    (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    ∃ t < numItersK2,
      (((iterA0 0x200028 t).toNat / 2 ^ 51 : Nat) : Int) = c0 ∧
      (((iterA0 0x200028 t).truncate 32).toInt / 2 ^ 21) = c1 := by
  set lo32 : Nat := if 0 ≤ c1 then (2 ^ 21 * c1).toNat else (2 ^ 32 + 2 ^ 21 * c1).toNat
  have hlo32_bound : lo32 + 2 ^ 21 ≤ 2 ^ 32 := by dsimp only [lo32]; split <;> omega
  set base0 : Nat := c0.toNat * 2 ^ 51 + lo32
  have hbase0_lo : 2 ^ 21 ≤ base0 := by dsimp only [base0, lo32]; split <;> omega
  -- Pick b ∈ {0, 1} so (base0 + b * 2^32) % 0x200028 is NOT in [1, 40]
  set step : Nat := 0x200028
  have hoff : (2 ^ 32) % step = 2015272 := by decide
  set b : Nat := if 1 ≤ base0 % step ∧ base0 % step ≤ 40 then 1 else 0
  set base : Nat := base0 + b * 2 ^ 32
  have hrem_ok : base % step = 0 ∨ 40 < base % step := by
    dsimp only [base, b]
    split
    · next h =>
      have h1 : (base0 + 1 * 2 ^ 32) % step = (base0 % step + 2015272) % step := by
        rw [Nat.one_mul, Nat.add_mod, hoff]
      rw [h1]
      have hlt : base0 % step + 2015272 < step := by dsimp only [step] at h ⊢; omega
      rw [Nat.mod_eq_of_lt hlt]
      right; omega
    · next h =>
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
  set r : Nat := (step - base % step) % step
  have hr_lt : r < 2 ^ 21 := by
    dsimp only [r, step] at hrem_ok ⊢
    rcases hrem_ok with h0 | hgt
    · rw [h0]; decide
    · have : base % 0x200028 < 0x200028 := Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  set z : Nat := base + r
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, base, base0, b]; split <;> omega
  have hz_pos : 0 < z := by dsimp only [z, base]; omega
  have hz_div : z % step = 0 := by
    dsimp only [z, r]
    by_cases h0 : base % step = 0
    · rw [h0]; simp [h0]
    · have hlt : base % step < step := Nat.mod_lt _ (by decide)
      have hsub_lt : step - base % step < step := by omega
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt (a := step - base % step) hsub_lt,
          show base % step + (step - base % step) = step by omega]
      exact Nat.mod_self step
  set m : Nat := z / step
  have hzm : step * m = z := by
    have := Nat.div_add_mod z step
    rw [hz_div, Nat.add_zero] at this
    exact this
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, Nat.mul_zero] at hzm
    omega
  have hmN : m ≤ numItersK2 := by
    have hbound_m : step * m < step * numItersK2 := by
      have hbig : 2 ^ 64 ≤ step * numItersK2 := by dsimp only [step]; unfold numItersK2; norm_num
      omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hbound_m)
  refine ⟨numItersK2 - m, by omega, ?_, ?_⟩
  · rw [iterA0_of_mul iterA0_k2_N hm1 hmN, hzm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz_lt]
    have hb_le : b ≤ 1 := by dsimp only [b]; split <;> decide
    have hlow : b * 2 ^ 32 + lo32 + r < 2 ^ 51 := by
      have h1 : b * 2 ^ 32 ≤ 2 ^ 32 := Nat.mul_le_mul_right _ hb_le
      have h2 : lo32 + r ≤ 2 ^ 32 := by omega
      have h3 : 2 ^ 32 + 2 ^ 32 < 2 ^ 51 := by norm_num
      linarith
    have hz_eq : z = 2 ^ 51 * c0.toNat + (b * 2 ^ 32 + lo32 + r) := by dsimp only [z, base, base0]; ring
    rw [hz_eq, Nat.mul_add_div (by positivity : 0 < 2 ^ 51), Nat.div_eq_of_lt hlow, Nat.add_zero]
    exact Int.toNat_of_nonneg hc0_lo
  · rw [iterA0_of_mul iterA0_k2_N hm1 hmN, hzm]
    have htr : (BitVec.ofNat 64 z).truncate 32 = BitVec.ofNat 32 (lo32 + r) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hz_lt, Nat.mod_eq_of_lt (by omega : lo32 + r < 2 ^ 32)]
      have hz_eq : z = (c0.toNat * 2 ^ 19 + b) * 2 ^ 32 + (lo32 + r) := by
        dsimp only [z, base, base0]; ring
      rw [hz_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have htr_int : BitVec.ofNat 32 (lo32 + r) = BitVec.ofInt 32 (2 ^ 21 * c1 + r) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_eq_of_lt (by omega : lo32 + r < 2 ^ 32)]
      dsimp only [lo32]
      split
      · have hmod : (2 ^ 21 * c1 + r) % ((2 ^ 32 : Nat) : Int) = 2 ^ 21 * c1 + r :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]; omega
      · have hmod : (2 ^ 21 * c1 + r) % ((2 ^ 32 : Nat) : Int) = 2 ^ 32 + 2 ^ 21 * c1 + r := by
          rw [show (2 ^ 21 * c1 + r) % ((2 ^ 32 : Nat) : Int) =
              (2 ^ 21 * c1 + r + ((2 ^ 32 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) by rw [Int.add_emod_right]]
          rw [show 2 ^ 21 * c1 + (r : Int) + ((2 ^ 32 : Nat) : Int) = 2 ^ 32 + 2 ^ 21 * c1 + (r : Int) by push_cast; ring]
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

structure LoopInv (step : Nat) (ux vx uy vy : Int) (targetIdx : Nat) (targetNorm : Int)
    (t : Nat) (state : State) : Prop where
  pc_eq : state.pc = 0x1010#64
  a0_eq : state.getReg .x10 = iterA0 step t
  a1_eq : state.getReg .x11 = BitVec.ofNat 64 step
  ux_eq : state.getReg .x8 = BitVec.ofInt 64 ux
  vx_eq : state.getReg .x9 = BitVec.ofInt 64 vx
  uy_eq : state.getReg .x18 = BitVec.ofInt 64 uy
  vy_eq : state.getReg .x19 = BitVec.ofInt 64 vy
  best_ok : BestInv (BitVec.ofNat 64 step) ux vx uy vy state (decide (targetIdx < t)) targetNorm

/-- Tail instructions 20 (`sub x10, x10, x11`) and 21 (`bne x10, x0, -68`) in 2 cycles. -/
private theorem loop_tail {regions : MemoryRegions} {step N : Nat}
    {ux vx uy vy targetNorm : Int} {targetIdx t : Nat}
    (hN_zero : iterA0 step N = 0#64)
    (hN_ne : ∀ j < N, iterA0 step j ≠ 0#64)
    (htarget : targetIdx < N)
    (s : State)
    (hpc : s.pc = 0x1050#64)
    (ha0 : s.getReg .x10 = iterA0 step t)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 step)
    (hux : s.getReg .x8 = BitVec.ofInt 64 ux)
    (hvx : s.getReg .x9 = BitVec.ofInt 64 vx)
    (huy : s.getReg .x18 = BitVec.ofInt 64 uy)
    (hvy : s.getReg .x19 = BitVec.ofInt 64 vy)
    (ht0_last : t + 1 = N → s.getReg .x5 = 1#64)
    (hbest : BestInv (BitVec.ofNat 64 step) ux vx uy vy s (decide (targetIdx < t + 1)) targetNorm) :
    ∃ s', GuardedRunsLE regions image s s' 2 ∧
      (t + 1 < N → LoopInv step ux vx uy vy targetIdx targetNorm (t + 1) s') ∧
      (t + 1 = N → s'.pc = 0x1058#64 ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x5 = 1#64 ∧
        BestInv (BitVec.ofNat 64 step) ux vx uy vy s' true targetNorm) := by
  set s1 := execInstrBr s (.SUB .x10 .x10 .x11) with hs1
  have hr1 : GuardedRunsLE regions image s s1 1 :=
    GuardedRunsLE.ordinary (fetch_20 s hpc) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs1])
  have hpc1 : s1.pc = 0x1054#64 := by simp [hs1, execInstrBr, hpc, pc_setPC]
  have ha0_1 : s1.getReg .x10 = iterA0 step (t + 1) := by
    simp only [hs1, execInstrBr, getReg_setPC, ha0, ha1]
    rw [getReg_setReg_eq _ _ _ (by decide), iterA0_step]
  have ha1_1 : s1.getReg .x11 = BitVec.ofNat 64 step := by simp [hs1, execInstrBr, getReg_setReg_ne, ha1]
  have hux_1 : s1.getReg .x8 = BitVec.ofInt 64 ux := by simp [hs1, execInstrBr, getReg_setReg_ne, hux]
  have hvx_1 : s1.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs1, execInstrBr, getReg_setReg_ne, hvx]
  have huy_1 : s1.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs1, execInstrBr, getReg_setReg_ne, huy]
  have hvy_1 : s1.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs1, execInstrBr, getReg_setReg_ne, hvy]
  have ht0_1 : s1.getReg .x5 = s.getReg .x5 := by simp [hs1, execInstrBr, getReg_setReg_ne]
  have hbest_1 : BestInv (BitVec.ofNat 64 step) ux vx uy vy s1 (decide (targetIdx < t + 1)) targetNorm :=
    hbest.preserve_regs
      (by simp [hs1, execInstrBr, getReg_setReg_ne])
      (by simp [hs1, execInstrBr, getMem_setPC, getMem_setReg])
      (by simp [hs1, execInstrBr, getMem_setPC, getMem_setReg])
  set s2 := execInstrBr s1 (.BNE .x10 .x0 (BitVec.ofInt 13 (-68))) with hs2
  have hr2 : GuardedRunsLE regions image s1 s2 1 :=
    GuardedRunsLE.ordinary (fetch_21 s1 hpc1) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs2])
  refine ⟨s2, hr1.thenDo hr2, ?_, ?_⟩
  · intro hlt
    have hne : s1.getReg .x10 ≠ s1.getReg .x0 := by
      rw [ha0_1, getReg_x0]; exact hN_ne (t + 1) hlt
    have hs2_eq : s2 = s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-68))) :=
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
      rw [ha0_1, heq, hN_zero, getReg_x0]
    have hs2_eq : s2 = s1.setPC (s1.pc + 4) := exec_bne_false s1 .x10 .x0 _ hzero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs2_eq, pc_setPC, hpc1]; decide
    · rw [hs2_eq, getReg_setPC, ha0_1, heq, hN_zero]
    · rw [hs2_eq, getReg_setPC, ht0_1, ht0_last heq]
    · have hlt_t : decide (targetIdx < t + 1) = true := by
        rw [heq]; exact decide_eq_true htarget
      rw [hlt_t] at hbest_1
      exact hbest_1.preserve_regs (by rw [hs2_eq, getReg_setPC])
        (by rw [hs2_eq, getMem_setPC]) (by rw [hs2_eq, getMem_setPC])

/-- One full iteration of `Enum23` from `pc = 0x1010` in at most 24 cycles. -/
private theorem loop_step {regions : MemoryRegions} {step N : Nat}
    {ux vx uy vy targetNorm : Int} {targetIdx t : Nat}
    (hN_zero : iterA0 step N = 0#64)
    (hN_ne : ∀ j < N, iterA0 step j ≠ 0#64)
    (hN_last : (((iterA0 step (N - 1)).truncate 32).sshiftRight 21).signExtend 64 = 1#64)
    (htarget : targetIdx < N)
    (hux_b : |ux| < (2 : Int) ^ 17) (hvx_b : |vx| < (2 : Int) ^ 17)
    (huy_b : |uy| < (2 : Int) ^ 17) (hvy_b : |vy| < (2 : Int) ^ 17)
    (htarget_hit : t = targetIdx →
      let c0 : Int := (((iterA0 step t).toNat / 2 ^ 51 : Nat) : Int)
      let c1 : Int := ((iterA0 step t).truncate 32).toInt / 2 ^ 21
      let tx := c0 * ux + c1 * vx
      let ty := c0 * uy + c1 * vy
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = targetNorm)
    (hacc0 : accessValid (BitVec.ofNat 64 step + signExtend12 0#12) 8 = true)
    (hacc1 : accessValid (BitVec.ofNat 64 step + signExtend12 8#12) 8 = true)
    (hperm0 : regions.permits image (BitVec.ofNat 64 step + signExtend12 0#12).toNat 8 true = true)
    (hperm1 : regions.permits image (BitVec.ofNat 64 step + signExtend12 8#12).toNat 8 true = true)
    (s : State) (hinv : LoopInv step ux vx uy vy targetIdx targetNorm t s) :
    ∃ s', GuardedRunsLE regions image s s' 24 ∧
      (t + 1 < N → LoopInv step ux vx uy vy targetIdx targetNorm (t + 1) s') ∧
      (t + 1 = N → s'.pc = 0x1058#64 ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x5 = 1#64 ∧
        BestInv (BitVec.ofNat 64 step) ux vx uy vy s' true targetNorm) := by
  set outBase := BitVec.ofNat 64 step
  set c0 : Int := (((iterA0 step t).toNat / 2 ^ 51 : Nat) : Int)
  set c1 : Int := ((iterA0 step t).truncate 32).toInt / 2 ^ 21
  have hc0_lo : 0 ≤ c0 := Int.natCast_nonneg _
  have hc0_hi : c0 < (2 : Int) ^ 13 := by
    have hlt := (iterA0 step t).isLt
    dsimp only [c0]; omega
  have hc1_b := sraiw21_bounds (iterA0 step t)
  set tx : Int := c0 * ux + c1 * vx
  set ty : Int := c0 * uy + c1 * vy
  have htx_b : -(2 : Int) ^ 31 ≤ tx ∧ tx < (2 : Int) ^ 31 := by
    have h1 := abs_lt.mp hux_b
    have h2 := abs_lt.mp hvx_b
    dsimp only [tx]; constructor <;> nlinarith
  have hty_b : -(2 : Int) ^ 31 ≤ ty ∧ ty < (2 : Int) ^ 31 := by
    have h1 := abs_lt.mp huy_b
    have h2 := abs_lt.mp hvy_b
    dsimp only [ty]; constructor <;> nlinarith
  set n : Int := tx * tx + ty * ty
  have hn_lo : 0 ≤ n := by dsimp only [n]; nlinarith
  have hn_hi : n ≤ (2 : Int) ^ 63 := by
    have h1 : tx * tx ≤ (2 : Int) ^ 62 := by nlinarith
    have h2 : ty * ty ≤ (2 : Int) ^ 62 := by nlinarith
    dsimp only [n]; omega
  -- Step 4: srli x6, x10, 51 (1 cyc)
  set s4 := execInstrBr s (.SRLI .x6 .x10 51#6) with hs4
  have hr4 : GuardedRunsLE regions image s s4 1 :=
    GuardedRunsLE.ordinary (fetch_4 s hinv.pc_eq) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs4])
  have hpc4 : s4.pc = 0x1014#64 := by simp [hs4, execInstrBr, hinv.pc_eq, pc_setPC]
  have hx6_4 : s4.getReg .x6 = BitVec.ofInt 64 c0 := by
    simp only [hs4, execInstrBr, getReg_setPC, hinv.a0_eq]
    rw [getReg_setReg_eq _ _ _ (by decide), show (51#6 : BitVec 6).toNat = 51 by rfl]
    exact srli51_eq_ofInt (iterA0 step t)
  have ha0_4 : s4.getReg .x10 = iterA0 step t := by simp [hs4, execInstrBr, getReg_setReg_ne, hinv.a0_eq]
  have ha1_4 : s4.getReg .x11 = outBase := by
    simp only [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    exact hinv.a1_eq
  have hux_4 : s4.getReg .x8 = BitVec.ofInt 64 ux := by simp [hs4, execInstrBr, getReg_setReg_ne, hinv.ux_eq]
  have hvx_4 : s4.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs4, execInstrBr, getReg_setReg_ne, hinv.vx_eq]
  have huy_4 : s4.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs4, execInstrBr, getReg_setReg_ne, hinv.uy_eq]
  have hvy_4 : s4.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs4, execInstrBr, getReg_setReg_ne, hinv.vy_eq]
  have hbest_4 : BestInv outBase ux vx uy vy s4 (decide (targetIdx < t)) targetNorm :=
    hinv.best_ok.preserve_regs
      (by simp [hs4, execInstrBr, getReg_setReg_ne])
      (by simp [hs4, execInstrBr, getMem_setPC, getMem_setReg])
      (by simp [hs4, execInstrBr, getMem_setPC, getMem_setReg])
  -- Step 5: sraiw x5, x10, 21 (1 cyc)
  set s5 := (s4.setReg .x5 ((((s4.getReg .x10).truncate 32).sshiftRight (21#5).toNat).signExtend 64)).setPC (s4.pc + 4) with hs5
  have hr5 : GuardedRunsLE regions image s4 s5 1 :=
    GuardedRunsLE.ordinary (fetch_5 s4 hpc4) rfl (by simp [ordinaryStep, hs5])
  have hpc5 : s5.pc = 0x1018#64 := by simp [hs5, hpc4, pc_setPC]
  have hx5_5 : s5.getReg .x5 = BitVec.ofInt 64 c1 := by
    simp only [hs5, getReg_setPC, ha0_4]
    rw [getReg_setReg_eq _ _ _ (by decide), show (21#5 : BitVec 5).toNat = 21 by rfl]
    exact sraiw21_eq_ofInt (iterA0 step t)
  have ht0_last_5 : t + 1 = N → s5.getReg .x5 = 1#64 := by
    intro heq
    have ht_eq : t = N - 1 := by omega
    simp only [hs5, getReg_setPC, ha0_4, ht_eq]
    rw [getReg_setReg_eq _ _ _ (by decide), show (21#5 : BitVec 5).toNat = 21 by rfl]
    exact hN_last
  have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 c0 := by simp [hs5, getReg_setReg_ne, hx6_4]
  have ha0_5 : s5.getReg .x10 = iterA0 step t := by simp [hs5, getReg_setReg_ne, ha0_4]
  have ha1_5 : s5.getReg .x11 = outBase := by simp [hs5, getReg_setReg_ne, ha1_4]
  have hux_5 : s5.getReg .x8 = BitVec.ofInt 64 ux := by simp [hs5, getReg_setReg_ne, hux_4]
  have hvx_5 : s5.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs5, getReg_setReg_ne, hvx_4]
  have huy_5 : s5.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs5, getReg_setReg_ne, huy_4]
  have hvy_5 : s5.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs5, getReg_setReg_ne, hvy_4]
  have hbest_5 : BestInv outBase ux vx uy vy s5 (decide (targetIdx < t)) targetNorm :=
    hbest_4.preserve_regs (by simp [hs5, getReg_setReg_ne])
      (by simp [hs5, getMem_setPC, getMem_setReg]) (by simp [hs5, getMem_setPC, getMem_setReg])
  -- Steps 6, 7, 8: tx = c0*ux + c1*vx (5 cyc)
  set s6 := execInstrBr s5 (.MUL .x7 .x6 .x8) with hs6
  have hr6 : GuardedRunsLE regions image s5 s6 2 :=
    GuardedRunsLE.ordinary (fetch_6 s5 hpc5) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs6])
  have hpc6 : s6.pc = 0x101c#64 := by simp [hs6, execInstrBr, hpc5, pc_setPC]
  have hx7_6 : s6.getReg .x7 = BitVec.ofInt 64 (c0 * ux) := by
    simp only [hs6, execInstrBr, getReg_setPC, hx6_5, hux_5, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  set s7 := execInstrBr s6 (.MUL .x28 .x5 .x9) with hs7
  have hr7 : GuardedRunsLE regions image s6 s7 2 :=
    GuardedRunsLE.ordinary (fetch_7 s6 hpc6) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs7])
  have hpc7 : s7.pc = 0x1020#64 := by simp [hs7, execInstrBr, hpc6, pc_setPC]
  have hx28_7 : s7.getReg .x28 = BitVec.ofInt 64 (c1 * vx) := by
    have hx5_6 : s6.getReg .x5 = BitVec.ofInt 64 c1 := by simp [hs6, execInstrBr, getReg_setReg_ne, hx5_5]
    have hvx_6 : s6.getReg .x9 = BitVec.ofInt 64 vx := by simp [hs6, execInstrBr, getReg_setReg_ne, hvx_5]
    simp only [hs7, execInstrBr, getReg_setPC, hx5_6, hvx_6, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  have hx7_7 : s7.getReg .x7 = BitVec.ofInt 64 (c0 * ux) := by simp [hs7, execInstrBr, getReg_setReg_ne, hx7_6]
  set s8 := execInstrBr s7 (.ADD .x29 .x7 .x28) with hs8
  have hr8 : GuardedRunsLE regions image s7 s8 1 :=
    GuardedRunsLE.ordinary (fetch_8 s7 hpc7) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs8])
  have hpc8 : s8.pc = 0x1024#64 := by simp [hs8, execInstrBr, hpc7, pc_setPC]
  have hx29_8 : s8.getReg .x29 = BitVec.ofInt 64 tx := by
    simp only [hs8, execInstrBr, getReg_setPC, hx7_7, hx28_7, ← BitVec.ofInt_add]
    exact getReg_setReg_eq _ _ _ (by decide)
  -- Steps 9, 10, 11: ty = c0*uy + c1*vy (5 cyc)
  set s9 := execInstrBr s8 (.MUL .x7 .x6 .x18) with hs9
  have hr9 : GuardedRunsLE regions image s8 s9 2 :=
    GuardedRunsLE.ordinary (fetch_9 s8 hpc8) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs9])
  have hpc9 : s9.pc = 0x1028#64 := by simp [hs9, execInstrBr, hpc8, pc_setPC]
  have hx7_9 : s9.getReg .x7 = BitVec.ofInt 64 (c0 * uy) := by
    have hx6_8 : s8.getReg .x6 = BitVec.ofInt 64 c0 := by simp [hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, hx6_5]
    have huy_8 : s8.getReg .x18 = BitVec.ofInt 64 uy := by simp [hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, huy_5]
    simp only [hs9, execInstrBr, getReg_setPC, hx6_8, huy_8, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  set s10 := execInstrBr s9 (.MUL .x28 .x5 .x19) with hs10
  have hr10 : GuardedRunsLE regions image s9 s10 2 :=
    GuardedRunsLE.ordinary (fetch_10 s9 hpc9) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs10])
  have hpc10 : s10.pc = 0x102c#64 := by simp [hs10, execInstrBr, hpc9, pc_setPC]
  have hx28_10 : s10.getReg .x28 = BitVec.ofInt 64 (c1 * vy) := by
    have hx5_9 : s9.getReg .x5 = BitVec.ofInt 64 c1 := by simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, hx5_5]
    have hvy_9 : s9.getReg .x19 = BitVec.ofInt 64 vy := by simp [hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, hvy_5]
    simp only [hs10, execInstrBr, getReg_setPC, hx5_9, hvy_9, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  have hx7_10 : s10.getReg .x7 = BitVec.ofInt 64 (c0 * uy) := by simp [hs10, execInstrBr, getReg_setReg_ne, hx7_9]
  set s11 := execInstrBr s10 (.ADD .x30 .x7 .x28) with hs11
  have hr11 : GuardedRunsLE regions image s10 s11 1 :=
    GuardedRunsLE.ordinary (fetch_11 s10 hpc10) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs11])
  have hpc11 : s11.pc = 0x1030#64 := by simp [hs11, execInstrBr, hpc10, pc_setPC]
  have hx30_11 : s11.getReg .x30 = BitVec.ofInt 64 ty := by
    simp only [hs11, execInstrBr, getReg_setPC, hx7_10, hx28_10, ← BitVec.ofInt_add]
    exact getReg_setReg_eq _ _ _ (by decide)
  have hx29_11 : s11.getReg .x29 = BitVec.ofInt 64 tx := by
    simp [hs11, hs10, hs9, execInstrBr, getReg_setReg_ne, hx29_8]
  -- Steps 12, 13, 14, 15: n = -(tx^2 + ty^2) (6 cyc)
  set s12 := execInstrBr s11 (.MUL .x7 .x29 .x29) with hs12
  have hr12 : GuardedRunsLE regions image s11 s12 2 :=
    GuardedRunsLE.ordinary (fetch_12 s11 hpc11) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs12])
  have hpc12 : s12.pc = 0x1034#64 := by simp [hs12, execInstrBr, hpc11, pc_setPC]
  have hx7_12 : s12.getReg .x7 = BitVec.ofInt 64 (tx * tx) := by
    simp only [hs12, execInstrBr, getReg_setPC, hx29_11, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  set s13 := execInstrBr s12 (.MUL .x28 .x30 .x30) with hs13
  have hr13 : GuardedRunsLE regions image s12 s13 2 :=
    GuardedRunsLE.ordinary (fetch_13 s12 hpc12) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs13])
  have hpc13 : s13.pc = 0x1038#64 := by simp [hs13, execInstrBr, hpc12, pc_setPC]
  have hx28_13 : s13.getReg .x28 = BitVec.ofInt 64 (ty * ty) := by
    have hx30_12 : s12.getReg .x30 = BitVec.ofInt 64 ty := by simp [hs12, execInstrBr, getReg_setReg_ne, hx30_11]
    simp only [hs13, execInstrBr, getReg_setPC, hx30_12, ← BitVec.ofInt_mul]
    exact getReg_setReg_eq _ _ _ (by decide)
  have hx7_13 : s13.getReg .x7 = BitVec.ofInt 64 (tx * tx) := by simp [hs13, execInstrBr, getReg_setReg_ne, hx7_12]
  set s14 := execInstrBr s13 (.ADD .x31 .x7 .x28) with hs14
  have hr14 : GuardedRunsLE regions image s13 s14 1 :=
    GuardedRunsLE.ordinary (fetch_14 s13 hpc13) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs14])
  have hpc14 : s14.pc = 0x103c#64 := by simp [hs14, execInstrBr, hpc13, pc_setPC]
  have hx31_14 : s14.getReg .x31 = BitVec.ofInt 64 n := by
    simp only [hs14, execInstrBr, getReg_setPC, hx7_13, hx28_13, ← BitVec.ofInt_add]
    exact getReg_setReg_eq _ _ _ (by decide)
  set s15 := execInstrBr s14 (.SUB .x31 .x0 .x31) with hs15
  have hr15 : GuardedRunsLE regions image s14 s15 1 :=
    GuardedRunsLE.ordinary (fetch_15 s14 hpc14) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs15])
  have hpc15 : s15.pc = 0x1040#64 := by simp [hs15, execInstrBr, hpc14, pc_setPC]
  have hx31_15 : s15.getReg .x31 = BitVec.ofInt 64 (-n) := by
    simp only [hs15, execInstrBr, getReg_setPC, getReg_x0, hx31_14]
    rw [getReg_setReg_eq _ _ _ (by decide)]
    change BitVec.ofInt 64 0 - BitVec.ofInt 64 n = BitVec.ofInt 64 (-n)
    rw [ofInt_sub]; simp
  have hx29_15 : s15.getReg .x29 = BitVec.ofInt 64 tx := by
    simp [hs15, hs14, hs13, hs12, execInstrBr, getReg_setReg_ne, hx29_11]
  have hx30_15 : s15.getReg .x30 = BitVec.ofInt 64 ty := by
    simp [hs15, hs14, hs13, hs12, execInstrBr, getReg_setReg_ne, hx30_11]
  have hx5_15 : s15.getReg .x5 = s5.getReg .x5 := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne]
  have ha0_15 : s15.getReg .x10 = iterA0 step t := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, ha0_5]
  have ha1_15 : s15.getReg .x11 = outBase := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, ha1_5]
  have hux_15 : s15.getReg .x8 = BitVec.ofInt 64 ux := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, hux_5]
  have hvx_15 : s15.getReg .x9 = BitVec.ofInt 64 vx := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, hvx_5]
  have huy_15 : s15.getReg .x18 = BitVec.ofInt 64 uy := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, huy_5]
  have hvy_15 : s15.getReg .x19 = BitVec.ofInt 64 vy := by
    simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne, hvy_5]
  have hbest_15 : BestInv outBase ux vx uy vy s15 (decide (targetIdx < t)) targetNorm :=
    hbest_5.preserve_regs
      (by simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getReg_setReg_ne])
      (by simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getMem_setPC, getMem_setReg])
      (by simp [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, execInstrBr, getMem_setPC, getMem_setReg])
  -- Step 16: bgeu x20, x31, +16 (1 cyc)
  set s16 := execInstrBr s15 (.BGEU .x20 .x31 (BitVec.ofInt 13 16)) with hs16
  have hr16 : GuardedRunsLE regions image s15 s16 1 :=
    GuardedRunsLE.ordinary (fetch_16 s15 hpc15) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs16])
  have hr_to16 : GuardedRunsLE regions image s s16 19 :=
    (((((((((((hr4.thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14).thenDo hr15).thenDo hr16
  by_cases hskip : (s15.getReg .x31).toNat ≤ (s15.getReg .x20).toNat
  · -- Skip update -> 0x1050
    have hs16_eq : s16 = s15.setPC (s15.pc + signExtend13 (BitVec.ofInt 13 16)) :=
      exec_bgeu_true s15 .x20 .x31 _ hskip
    have hbest_15_next : BestInv outBase ux vx uy vy s15 (decide (targetIdx < t + 1)) targetNorm := by
      by_cases heq_t : t = targetIdx
      · have hhit := htarget_hit heq_t
        have hn_gt0 : 0 < n := hhit.1
        have hn_pos : 1 ≤ n := by omega
        have hn_eq : n = targetNorm := hhit.2
        have hx31_nat : (s15.getReg .x31).toNat = 2 ^ 64 - n.toNat := by
          rw [hx31_15]; exact ofInt_neg_norm_toNat hn_pos hn_hi
        rcases hbest_15 with ⟨_, h20_0⟩ | ⟨B, bc0, bc1, hB1, hB2, _, h20_B, hbx1, hbx2, hby1, hby2, hbnorm, hm0, hm1⟩
        · rw [h20_0, hx31_nat] at hskip
          have h0nat : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [h0nat] at hskip; omega
        · have hx20_nat : (s15.getReg .x20).toNat = 2 ^ 64 - B.toNat := by
            rw [h20_B]; exact ofInt_neg_norm_toNat (by omega) hB2
          rw [hx20_nat, hx31_nat] at hskip
          right
          exact ⟨B, bc0, bc1, hB1, hB2, fun _ => by omega, h20_B, hbx1, hbx2, hby1, hby2, hbnorm, hm0, hm1⟩
      · have hdec_eq : decide (targetIdx < t + 1) = decide (targetIdx < t) := by
          by_cases hlt : targetIdx < t
          · simp [hlt, show targetIdx < t + 1 by omega]
          · simp [hlt, show ¬ targetIdx < t + 1 by omega]
        rw [hdec_eq]; exact hbest_15
    have hbest_16 : BestInv outBase ux vx uy vy s16 (decide (targetIdx < t + 1)) targetNorm :=
      hbest_15_next.preserve_regs (by rw [hs16_eq, getReg_setPC])
        (by rw [hs16_eq, getMem_setPC]) (by rw [hs16_eq, getMem_setPC])
    obtain ⟨sf, hrf, hlt_f, heq_f⟩ := loop_tail hN_zero hN_ne htarget s16
      (by rw [hs16_eq, pc_setPC, hpc15]; decide)
      (by rw [hs16_eq, getReg_setPC, ha0_15])
      (by rw [hs16_eq, getReg_setPC, ha1_15])
      (by rw [hs16_eq, getReg_setPC, hux_15])
      (by rw [hs16_eq, getReg_setPC, hvx_15])
      (by rw [hs16_eq, getReg_setPC, huy_15])
      (by rw [hs16_eq, getReg_setPC, hvy_15])
      (fun h => by rw [hs16_eq, getReg_setPC, hx5_15]; exact ht0_last_5 h)
      hbest_16
    exact ⟨sf, (hr_to16.thenDo hrf).mono (by decide), hlt_f, heq_f⟩
  · -- Update best and store (tx, ty)
    have hlt_u : (s15.getReg .x20).toNat < (s15.getReg .x31).toNat := Nat.lt_of_not_ge hskip
    have hs16_eq : s16 = s15.setPC (s15.pc + 4) := exec_bgeu_false s15 .x20 .x31 _ hlt_u
    have hpc16 : s16.pc = 0x1044#64 := by rw [hs16_eq, pc_setPC, hpc15]; decide
    have hn_pos : 0 < n := by
      by_contra hle
      have hn0 : n = 0 := by omega
      rw [hx31_15, hn0, neg_zero, ofInt_zero_toNat] at hlt_u
      omega
    have hn_bound : decide (targetIdx < t + 1) = true → n ≤ targetNorm := by
      intro htrue
      have hlt_t1 : targetIdx < t + 1 := of_decide_eq_true htrue
      by_cases heq_t : t = targetIdx
      · exact le_of_eq (htarget_hit heq_t).2
      · have hlt_t : targetIdx < t := by omega
        have hdec_t : decide (targetIdx < t) = true := decide_eq_true hlt_t
        rw [hdec_t] at hbest_15
        rcases hbest_15 with ⟨hf, _⟩ | ⟨B, _, _, hB1, hB2, hB_le, h20_B, _⟩
        · simp at hf
        · have hx20_nat : (s15.getReg .x20).toNat = 2 ^ 64 - B.toNat := by
            rw [h20_B]; exact ofInt_neg_norm_toNat (by omega) hB2
          have hx31_nat : (s15.getReg .x31).toNat = 2 ^ 64 - n.toNat := by
            rw [hx31_15]; exact ofInt_neg_norm_toNat (by omega) hn_hi
          rw [hx20_nat, hx31_nat] at hlt_u
          have hB_t := hB_le rfl
          omega
    -- Step 17: addi x20, x31, 0 (1 cyc)
    set s17 := execInstrBr s16 (.ADDI .x20 .x31 0#12) with hs17
    have hr17 : GuardedRunsLE regions image s16 s17 1 :=
      GuardedRunsLE.ordinary (fetch_17 s16 hpc16) rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hs17])
    have hpc17 : s17.pc = 0x1048#64 := by simp [hs17, execInstrBr, hpc16, pc_setPC]
    have hx20_17 : s17.getReg .x20 = BitVec.ofInt 64 (-n) := by
      have hx31_16 : s16.getReg .x31 = BitVec.ofInt 64 (-n) := by rw [hs16_eq, getReg_setPC, hx31_15]
      simp [hs17, execInstrBr, getReg_setReg_eq, hx31_16, show signExtend12 0#12 = 0#64 by decide]
    have ha1_17 : s17.getReg .x11 = outBase := by simp [hs17, execInstrBr, getReg_setReg_ne, hs16_eq, ha1_15]
    have hx29_17 : s17.getReg .x29 = BitVec.ofInt 64 tx := by simp [hs17, execInstrBr, getReg_setReg_ne, hs16_eq, hx29_15]
    have hx30_17 : s17.getReg .x30 = BitVec.ofInt 64 ty := by simp [hs17, execInstrBr, getReg_setReg_ne, hs16_eq, hx30_15]
    -- Step 18: sd x29, 0(x11) (1 cyc)
    set s18 := execInstrBr s17 (.SD .x11 .x29 0#12) with hs18
    have hr18 : GuardedRunsLE regions image s17 s18 1 :=
      GuardedRunsLE.ordinary (fetch_18 s17 hpc17)
        (by simp only [instructionMemoryAllowed, memAccess, ha1_17]; exact hperm0)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha1_17]
            rw [hacc0]; simp [hs18])
    have hpc18 : s18.pc = 0x104c#64 := by simp [hs18, execInstrBr, hpc17, pc_setPC]
    have ha1_18 : s18.getReg .x11 = outBase := by simp [hs18, execInstrBr, getReg_setMem, ha1_17]
    have hx30_18 : s18.getReg .x30 = BitVec.ofInt 64 ty := by simp [hs18, execInstrBr, getReg_setMem, hx30_17]
    have hm0_18 : s18.getMem outBase = BitVec.ofInt 64 tx := by
      simp only [hs18, execInstrBr, getMem_setPC, ha1_17, hx29_17,
        show outBase + signExtend12 0#12 = outBase by simp [show signExtend12 0#12 = 0#64 by decide],
        getMem_setMem_eq]
    -- Step 19: sd x30, 8(x11) (1 cyc)
    set s19 := execInstrBr s18 (.SD .x11 .x30 8#12) with hs19
    have hr19 : GuardedRunsLE regions image s18 s19 1 :=
      GuardedRunsLE.ordinary (fetch_19 s18 hpc18)
        (by simp only [instructionMemoryAllowed, memAccess, ha1_18]; exact hperm1)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha1_18]
            rw [hacc1]; simp [hs19])
    have hpc19 : s19.pc = 0x1050#64 := by simp [hs19, execInstrBr, hpc18, pc_setPC]
    have hse8 : signExtend12 8#12 = 8#64 := by decide
    have hne_out : outBase ≠ outBase + 8#64 := by bv_omega
    have hm0_19 : s19.getMem outBase = BitVec.ofInt 64 tx := by
      simp only [hs19, execInstrBr, getMem_setPC, ha1_18, hse8]
      rw [getMem_setMem_ne _ _ _ _ hne_out, hm0_18]
    have hm1_19 : s19.getMem (outBase + 8) = BitVec.ofInt 64 ty := by
      simp only [hs19, execInstrBr, getMem_setPC, ha1_18, hx30_18, hse8]
      exact getMem_setMem_eq _ (outBase + 8#64) _
    have hx20_19 : s19.getReg .x20 = BitVec.ofInt 64 (-n) := by
      simp [hs19, hs18, execInstrBr, getReg_setMem, hx20_17]
    have hbest_19 : BestInv outBase ux vx uy vy s19 (decide (targetIdx < t + 1)) targetNorm := by
      right
      exact ⟨n, c0, c1, hn_pos, hn_hi, hn_bound, hx20_19, htx_b.1, htx_b.2, hty_b.1, hty_b.2, rfl, hm0_19, hm1_19⟩
    obtain ⟨sf, hrf, hlt_f, heq_f⟩ := loop_tail hN_zero hN_ne htarget s19 hpc19
      (by simp [hs19, hs18, hs17, execInstrBr, getReg_setMem, getReg_setReg_ne, hs16_eq, ha0_15])
      (by simp only [hs19, hs18, execInstrBr, getReg_setPC, getReg_setMem]; exact ha1_17)
      (by simp [hs19, hs18, hs17, execInstrBr, getReg_setMem, getReg_setReg_ne, hs16_eq, hux_15])
      (by simp [hs19, hs18, hs17, execInstrBr, getReg_setMem, getReg_setReg_ne, hs16_eq, hvx_15])
      (by simp [hs19, hs18, hs17, execInstrBr, getReg_setMem, getReg_setReg_ne, hs16_eq, huy_15])
      (by simp [hs19, hs18, hs17, execInstrBr, getReg_setMem, getReg_setReg_ne, hs16_eq, hvy_15])
      (fun h => by simp [hs19, hs18, hs17, execInstrBr, getReg_setMem, getReg_setReg_ne, hs16_eq, hx5_15]; exact ht0_last_5 h)
      hbest_19
    exact ⟨sf, (((hr_to16.thenDo hr17).thenDo hr18).thenDo hr19).thenDo hrf, hlt_f, heq_f⟩

/-- Induction over `m ≤ N` iterations of `Enum23`. -/
private theorem loop_run {regions : MemoryRegions} {step N : Nat}
    {ux vx uy vy targetNorm : Int} {targetIdx : Nat}
    (hN_pos : 0 < N)
    (hN_zero : iterA0 step N = 0#64)
    (hN_ne : ∀ j < N, iterA0 step j ≠ 0#64)
    (hN_last : (((iterA0 step (N - 1)).truncate 32).sshiftRight 21).signExtend 64 = 1#64)
    (htarget : targetIdx < N)
    (hux_b : |ux| < (2 : Int) ^ 17) (hvx_b : |vx| < (2 : Int) ^ 17)
    (huy_b : |uy| < (2 : Int) ^ 17) (hvy_b : |vy| < (2 : Int) ^ 17)
    (htarget_hit :
      let c0 : Int := (((iterA0 step targetIdx).toNat / 2 ^ 51 : Nat) : Int)
      let c1 : Int := ((iterA0 step targetIdx).truncate 32).toInt / 2 ^ 21
      let tx := c0 * ux + c1 * vx
      let ty := c0 * uy + c1 * vy
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = targetNorm)
    (hacc0 : accessValid (BitVec.ofNat 64 step + signExtend12 0#12) 8 = true)
    (hacc1 : accessValid (BitVec.ofNat 64 step + signExtend12 8#12) 8 = true)
    (hperm0 : regions.permits image (BitVec.ofNat 64 step + signExtend12 0#12).toNat 8 true = true)
    (hperm1 : regions.permits image (BitVec.ofNat 64 step + signExtend12 8#12).toNat 8 true = true)
    (s0 : State) (hinv0 : LoopInv step ux vx uy vy targetIdx targetNorm 0 s0) :
    ∀ m : Nat, m ≤ N →
      ∃ sm, GuardedRunsLE regions image s0 sm (24 * m) ∧
        (m < N → LoopInv step ux vx uy vy targetIdx targetNorm m sm) ∧
        (m = N → sm.pc = 0x1058#64 ∧ sm.getReg .x10 = 0#64 ∧ sm.getReg .x5 = 1#64 ∧
          BestInv (BitVec.ofNat 64 step) ux vx uy vy sm true targetNorm) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨s0, GuardedRunsLE.zero regions image s0, fun _ => hinv0, fun h => by omega⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < N := by omega
    obtain ⟨sm, hrm, hinv_m, _⟩ := ih (by omega)
    obtain ⟨sm1, hr_step, hlt_next, heq_next⟩ := loop_step hN_zero hN_ne hN_last htarget
      hux_b hvx_b huy_b hvy_b (fun h => by subst h; exact htarget_hit)
      hacc0 hacc1 hperm0 hperm1 sm (hinv_m hm_lt)
    refine ⟨sm1, ?_, hlt_next, heq_next⟩
    have hcyc : 24 * m + 24 = 24 * (m + 1) := by omega
    rw [← hcyc]
    exact hrm.thenDo hr_step

/-! ## Entry loads and `run_k1`, `run_k2` -/

private theorem init_loads {p k : Nat} (basis : Basis k) (step : Nat)
    (hout_eq : (dimensionRegions p k image spaceVal gammaNum gammaDen).output.1 = step)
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
    ∃ s4, GuardedRunsLE regions image s0 s4 4 ∧
      LoopInv step ux vx uy vy targetIdx targetNorm 0 s4 := by
  intro regions s0
  have hpc0 : s0.pc = 0x1000#64 := rfl
  have ha0_0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have ha1_0 : s0.getReg .x11 = BitVec.ofNat 64 step := by change BitVec.ofNat 64 regions.output.1 = _; rw [hout_eq]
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
  set s1 := execInstrBr s0 (.LD .x8 .x10 8#12) with hs1
  have hr1 : GuardedRunsLE regions image s0 s1 1 :=
    GuardedRunsLE.ordinary (fetch_0 s0 hpc0)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_0, haddr0, hnat0]; exact hperm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_0, haddr0, hacc0, ite_true, hs1])
  have hpc1 : s1.pc = 0x1004#64 := by simp [hs1, execInstrBr, hpc0, pc_setPC]
  have ha0_1 : s1.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [hs1, execInstrBr, getReg_setReg_ne, ha0_0]
  have hux_1 : s1.getReg .x8 = BitVec.ofInt 64 ux := by
    simp only [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_0, haddr0, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm0
  set s2 := execInstrBr s1 (.LD .x9 .x10 16#12) with hs2
  have hr2 : GuardedRunsLE regions image s1 s2 1 :=
    GuardedRunsLE.ordinary (fetch_1 s1 hpc1)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_1, haddr1, hnat1]; exact hperm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_1, haddr1, hacc1, ite_true, hs2])
  have hpc2 : s2.pc = 0x1008#64 := by simp [hs2, execInstrBr, hpc1, pc_setPC]
  have ha0_2 : s2.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [hs2, execInstrBr, getReg_setReg_ne, ha0_1]
  have hvx_2 : s2.getReg .x9 = BitVec.ofInt 64 vx := by
    simp only [hs2, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_1, haddr1, hs1, getMem_setPC, getMem_setReg, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm1
  set s3 := execInstrBr s2 (.LD .x18 .x10 24#12) with hs3
  have hr3 : GuardedRunsLE regions image s2 s3 1 :=
    GuardedRunsLE.ordinary (fetch_2 s2 hpc2)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_2, haddr2, hnat2]; exact hperm2)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_2, haddr2, hacc2, ite_true, hs3])
  have hpc3 : s3.pc = 0x100c#64 := by simp [hs3, execInstrBr, hpc2, pc_setPC]
  have ha0_3 : s3.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [hs3, execInstrBr, getReg_setReg_ne, ha0_2]
  have huy_3 : s3.getReg .x18 = BitVec.ofInt 64 uy := by
    simp only [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_2, haddr2, hs2, hs1, getMem_setPC, getMem_setReg, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm2
  set s4 := execInstrBr s3 (.LD .x19 .x10 32#12) with hs4
  have hr4 : GuardedRunsLE regions image s3 s4 1 :=
    GuardedRunsLE.ordinary (fetch_3 s3 hpc3)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_3, haddr3, hnat3]; exact hperm3)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_3, haddr3, hacc3, ite_true, hs4])
  refine ⟨s4, ((hr1.thenDo hr2).thenDo hr3).thenDo hr4, ?_⟩
  refine ⟨by simp [hs4, execInstrBr, hpc3, pc_setPC],
          by simp [hs4, execInstrBr, getReg_setReg_ne, ha0_3, iterA0_zero],
          by simp [hs4, hs3, hs2, hs1, execInstrBr, getReg_setReg_ne, ha1_0],
          by simp [hs4, hs3, hs2, execInstrBr, getReg_setReg_ne, hux_1],
          by simp [hs4, hs3, execInstrBr, getReg_setReg_ne, hvx_2],
          by simp [hs4, execInstrBr, getReg_setReg_ne, huy_3],
          by simp only [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq, ha0_3, haddr3, hs3, hs2, hs1, getMem_setPC, getMem_setReg, ne_eq, reduceCtorEq, not_false_eq_true]; exact hm3,
          ?_⟩
  left
  refine ⟨by simp, by simp [hs4, hs3, hs2, hs1, execInstrBr, getReg_setReg_ne, hx20_0]⟩

theorem run_k1 {p : Nat} (hkp : 1 ≤ p) (hpn : p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p 1 image spaceVal gammaNum gammaDen
    let result := execute image cycleVal
      (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen) (some regions)
    result.exit = .success ∧
      HermiteShortVector gammaNum gammaDen basis
        (riscvDimensionOutput p 1 gammaNum gammaDen result.state) ∧
      result.cycles ≤ cycleVal := by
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
      (BitVec.ofNat 64 0x200010 + signExtend12 0#12).toNat 8 true = true := by
    interval_cases p <;> decide
  have hsd1_perm : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image
      (BitVec.ofNat 64 0x200010 + signExtend12 8#12).toNat 8 true = true := by
    interval_cases p <;> decide
  have hsd0_acc : accessValid (BitVec.ofNat 64 0x200010 + signExtend12 0#12) 8 = true := by decide
  have hsd1_acc : accessValid (BitVec.ofNat 64 0x200010 + signExtend12 8#12) 8 = true := by decide
  have hout_ge : riscvDimensionOutputBase p 1 = 0x200010 := by
    interval_cases p <;> decide
  set ux := basis 0 0
  have hux_ne : ux ≠ 0 := by
    have hdet := input.1; rw [Matrix.det_fin_one] at hdet; exact hdet
  have hux_b : |ux| < (2 : Int) ^ 17 := by
    have hb : (basis 0 0).natAbs < 2 ^ riscvDimensionEntryBits p := input.2 0 0
    have hbits : riscvDimensionEntryBits p ≤ 17 := by interval_cases p <;> decide
    have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) hbits
    have hnat : ux.natAbs < 2 ^ 17 := lt_of_lt_of_le hb hpow
    rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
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
  obtain ⟨tidx, htidx, ht_c0⟩ := exists_targetIdx_k1
  obtain ⟨s4, hr_init, hinv0⟩ := init_loads basis 0x200010 houtBase_eq hperm0 hperm1 hperm2 hperm3 ux 0 0 0 hm0 hm1 hm2 hm3 tidx (ux * ux)
  have htarget_hit :
      let c0 : Int := (((iterA0 0x200010 tidx).toNat / 2 ^ 51 : Nat) : Int)
      let c1 : Int := ((iterA0 0x200010 tidx).truncate 32).toInt / 2 ^ 21
      let tx := c0 * ux + c1 * 0
      let ty := c0 * 0 + c1 * 0
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = ux * ux := by
    dsimp only; rw [ht_c0]
    refine ⟨?_, by ring⟩
    have : 0 < ux * ux := mul_self_pos.mpr hux_ne
    linarith
  have hlast_k1 : (((iterA0 0x200010 (numItersK1 - 1)).truncate 32).sshiftRight 21).signExtend 64 = 1#64 := by
    rw [iterA0_k1_pred]; exact sraiw21_k1_last
  obtain ⟨sf, hr_loop, _, hdone⟩ := loop_run (by decide) iterA0_k1_N (fun j hj => iterA0_k1_ne_zero hj)
    hlast_k1 htidx hux_b (by decide) (by decide) (by decide)
    htarget_hit hsd0_acc hsd1_acc hsd0_perm hsd1_perm s4 hinv0 numItersK1 le_rfl
  obtain ⟨hpc_f, ha0_f, ht0_f, hbest_f⟩ := hdone rfl
  have hr_all : GuardedRunsLE (dimensionRegions p 1 image spaceVal gammaNum gammaDen) image
      (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen) sf (cycleVal - 1) :=
    (hr_init.thenDo hr_loop).mono (by decide)
  obtain ⟨cycles, hcyc_le, hexec⟩ := hr_all.halt_success (fetch_22 sf hpc_f) ht0_f ha0_f
  have hcyc_eq : cycleVal - 1 + 1 = cycleVal := by decide
  rw [hcyc_eq] at hcyc_le hexec
  dsimp only; rw [hexec]
  refine ⟨rfl, ?_, hcyc_le⟩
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
      funext i; fin_cases i
      unfold riscvDimensionOutput; rw [hlimbs]
      simp only [Nat.zero_mul, hout_ge]
      change decodeSigned 1 (fun _ => sf.getMem (BitVec.ofNat 64 0x200010)) = bc0 * ux
      rw [hm_out0]
      exact decodeSigned_signedLimb (limbs := 1) (by decide) (bc0 * ux) (by omega) (by omega)
    rw [hout_val]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; exact mul_ne_zero hbc0_ne hux_ne (congrFun h0 0)
    · refine ⟨fun _ => bc0, fun i => ?_⟩; fin_cases i; simp [ux, mul_comm]
    · unfold HermiteLengthBound
      have hsq : squaredNorm (fun _ : Fin 1 => bc0 * ux) = B := by simp [squaredNorm]; linarith
      rw [hsq, Matrix.det_fin_one]
      have hsqrt_le : Real.sqrt (B : ℝ) ≤ |(ux : ℝ)| := by
        rw [Real.sqrt_le_iff]; refine ⟨abs_nonneg _, ?_⟩; rw [sq_abs, sq]; exact_mod_cast hB_t
      have hgamma_ge1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by unfold gammaNum gammaDen; norm_num
      have hpow1 : |(ux : ℝ)| ^ ((1 : ℝ)⁻¹) = |(ux : ℝ)| := by simp
      rw [Nat.cast_one, hpow1]
      nlinarith [abs_nonneg (ux : ℝ)]

theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let regions := dimensionRegions 2 2 image spaceVal gammaNum gammaDen
    let result := execute image cycleVal
      (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen) (some regions)
    result.exit = .success ∧
      HermiteShortVector gammaNum gammaDen basis
        (riscvDimensionOutput 2 2 gammaNum gammaDen result.state) ∧
      result.cycles ≤ cycleVal := by
  have hperm0 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 8) 8 false = true := by decide
  have hperm1 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 16) 8 false = true := by decide
  have hperm2 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 24) 8 false = true := by decide
  have hperm3 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image (DIMENSION_INPUT_BASE + 32) 8 false = true := by decide
  have houtBase_eq : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).output.1 = 0x200028 := by decide
  have hsd0_perm : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (BitVec.ofNat 64 0x200028 + signExtend12 0#12).toNat 8 true = true := by decide
  have hsd1_perm : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (BitVec.ofNat 64 0x200028 + signExtend12 8#12).toNat 8 true = true := by decide
  have hsd0_acc : accessValid (BitVec.ofNat 64 0x200028 + signExtend12 0#12) 8 = true := by decide
  have hsd1_acc : accessValid (BitVec.ofNat 64 0x200028 + signExtend12 8#12) 8 = true := by decide
  have hbound : ∀ i j : Fin 2, |basis i j| < (2 : Int) ^ 17 := by
    intro i j
    have hb : (basis i j).natAbs < 2 ^ riscvDimensionEntryBits 2 := input.2 i j
    have hbits : riscvDimensionEntryBits 2 = 17 := by decide
    rw [hbits] at hb
    rw [Int.abs_eq_natAbs]; exact_mod_cast hb
  obtain ⟨tc0, tc1, htc0_lo, htc0_hi, htc1_lo, htc1_hi, htne, hwn_pos, hw_bound⟩ :=
    exists_dirichlet_short basis input.1 hbound
  obtain ⟨tidx, htidx, ht_c0, ht_c1⟩ := exists_targetIdx_k2 htc0_lo htc0_hi htc1_lo htc1_hi htne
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
  obtain ⟨s4, hr_init, hinv0⟩ := init_loads basis 0x200028 houtBase_eq hperm0 hperm1 hperm2 hperm3 ux vx uy vy hm0 hm1 hm2 hm3 tidx w.norm
  have htarget_hit :
      let c0 : Int := (((iterA0 0x200028 tidx).toNat / 2 ^ 51 : Nat) : Int)
      let c1 : Int := ((iterA0 0x200028 tidx).truncate 32).toInt / 2 ^ 21
      let tx := c0 * ux + c1 * vx
      let ty := c0 * uy + c1 * vy
      0 < tx * tx + ty * ty ∧ tx * tx + ty * ty = w.norm := by
    dsimp only; rw [ht_c0, ht_c1]
    exact ⟨hwn_pos, rfl⟩
  have hlast_k2 : (((iterA0 0x200028 (numItersK2 - 1)).truncate 32).sshiftRight 21).signExtend 64 = 1#64 := by
    rw [iterA0_k2_pred]; exact sraiw21_k2_last
  obtain ⟨sf, hr_loop, _, hdone⟩ := loop_run (by decide) iterA0_k2_N (fun j hj => iterA0_k2_ne_zero hj)
    hlast_k2 htidx (hbound 0 0) (hbound 0 1) (hbound 1 0) (hbound 1 1)
    htarget_hit hsd0_acc hsd1_acc hsd0_perm hsd1_perm s4 hinv0 numItersK2 le_rfl
  obtain ⟨hpc_f, ha0_f, ht0_f, hbest_f⟩ := hdone rfl
  have hr_all : GuardedRunsLE (dimensionRegions 2 2 image spaceVal gammaNum gammaDen) image
      (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen) sf (cycleVal - 1) := by
    have hsum : 4 + 24 * numItersK2 = cycleVal - 1 := by decide
    rw [← hsum]; exact hr_init.thenDo hr_loop
  obtain ⟨cycles, hcyc_le, hexec⟩ := hr_all.halt_success (fetch_22 sf hpc_f) ht0_f ha0_f
  have hcyc_eq : cycleVal - 1 + 1 = cycleVal := by decide
  rw [hcyc_eq] at hcyc_le hexec
  dsimp only; rw [hexec]
  refine ⟨rfl, ?_, hcyc_le⟩
  rcases hbest_f with ⟨hf, _⟩ | ⟨B, bc0, bc1, hB1, _, hB_le, _, hwx1, hwx2, hwy1, hwy2, hnorm, hm_out0, hm_out1⟩
  · simp at hf
  · set wf := linComb basis bc0 bc1
    have hB_t : B ≤ w.norm := hB_le rfl
    have hwf_norm : wf.norm = B := hnorm
    have hwf_bound : (250 : Int) ^ 2 * wf.norm ≤ (45301 : Int) ^ 2 * |basis.det| := by
      rw [hwf_norm]; nlinarith
    have hout_val : riscvDimensionOutput 2 2 gammaNum gammaDen sf = wf.toVector := by
      have hwfx1 : -(2 : Int) ^ 31 ≤ wf.x := hwx1
      have hwfx2 : wf.x < (2 : Int) ^ 31 := hwx2
      have hwfy1 : -(2 : Int) ^ 31 ≤ wf.y := hwy1
      have hwfy2 : wf.y < (2 : Int) ^ 31 := hwy2
      funext i; fin_cases i
      · change decodeSigned 1 (fun _ => sf.getMem (BitVec.ofNat 64 0x200028)) = wf.x
        rw [hm_out0]
        exact decodeSigned_signedLimb (limbs := 1) (by decide) wf.x (by omega) (by omega)
      · change decodeSigned 1 (fun _ => sf.getMem (BitVec.ofNat 64 0x200030)) = wf.y
        have haddr8 : BitVec.ofNat 64 0x200030 = BitVec.ofNat 64 0x200028 + 8 := by decide
        rw [haddr8, hm_out1]
        exact decodeSigned_signedLimb (limbs := 1) (by decide) wf.y (by omega) (by omega)
    rw [hout_val]
    exact short_of_norm_bound (by omega) (inLattice_linComb basis bc0 bc1) hwf_bound

end HermiteSVP.Enum23
