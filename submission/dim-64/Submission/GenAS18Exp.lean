import Submission.GenAS18Layout
import Submission.AS18Exp
import Submission.Fetch4
import Submission.BigIntMul
import Submission.BigIntDiv

/-!
# Certified RV64IM `as18_get_base` (`1925..1934`) & `as18_exp192` (`1935..2035`)

1. **`run_as18_get_base` / `call_as18_get_base`**: Computes `x28 = al.as18Base = al.bl.bkzEnd`,
   preserving memory and all registers except `x28, x31` (and `x30` in `call_as18_get_base`).
2. **`run_as18_exp192`**: Certifies the table-free Q192 fixed-point `exp(-x)` subroutine
   (`1935..2035`), proving exact equality with `HermiteSVP.AS18.exp192Raw x` in `(x10, x11, x12, x13)`
   while modifying ONLY `expBuf[4..29]` and `sb[0..31]` (`Exp192Mod al`).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.AS18

-- =====================================================================
-- 1. Pure BitVec / Step Helpers
-- =====================================================================

theorem step_bgeu_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (hbr : execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

theorem step_beq_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (hbr : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

theorem step_srli_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {sh : BitVec 6} {v1 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 sh)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = v1) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 >>> sh.toNat ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1]) hrd

theorem step_slli_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {sh : BitVec 6} {v1 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = v1) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 <<< sh.toNat ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1]) hrd

theorem step_or_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = v1) (h2 : s.getReg rs2 = v2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = (v1 ||| v2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1, h2]) hrd

theorem step_andi_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12} {v1 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ANDI rd rs1 imm)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = v1) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = (v1 &&& signExtend12 imm) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1]) hrd

private theorem bv64_shift_or_toNat (lo hi : BitVec 64) :
    ((lo >>> 12) ||| (hi <<< 52)).toNat = lo.toNat / 2 ^ 12 + (hi.toNat % 2 ^ 12) * 2 ^ 52 := by
  have h1 : (lo >>> 12).toNat = lo.toNat / 2 ^ 12 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< 52).toNat = (hi.toNat % 2 ^ 12) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft]
    have h64 : 2 ^ 64 = 2 ^ 12 * 2 ^ 52 := by decide
    rw [Nat.shiftLeft_eq, h64, Nat.mul_mod_mul_right]
  have hlt : lo.toNat / 2 ^ 12 < 2 ^ 52 := by
    have hlo := lo.isLt
    have h64 : 2 ^ 64 = 2 ^ 52 * 2 ^ 12 := by decide
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  rw [BitVec.toNat_or, h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.add_comm, Nat.mul_comm (hi.toNat % 2 ^ 12), Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_two_pow_mul]
  by_cases hi52 : i < 52
  · simp [hi52, show ¬(52 ≤ i) by omega]
  · have hpow : 2 ^ 52 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)]
    simp [hi52, show 52 ≤ i by omega]

private theorem rshift12_4words (w0 w1 w2 w3 : BitVec 64) :
    let x := w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat))
    ((w0 >>> 12) ||| (w1 <<< 52)).toNat +
      2 ^ 64 * (((w1 >>> 12) ||| (w2 <<< 52)).toNat +
        2 ^ 64 * (((w2 >>> 12) ||| (w3 <<< 52)).toNat +
          2 ^ 64 * (w3 >>> 12).toNat)) = x / 2 ^ 12 := by
  intro x
  rw [bv64_shift_or_toNat, bv64_shift_or_toNat, bv64_shift_or_toNat]
  have hw3 : (w3 >>> 12).toNat = w3.toNat / 2 ^ 12 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hw3]
  have hmod0 : w0.toNat % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by decide)
  have hpow : 2 ^ 64 = 2 ^ 12 * 2 ^ 52 := by decide
  have hx_eq : x = 2 ^ 12 * (w0.toNat / 2 ^ 12 + (w1.toNat % 2 ^ 12) * 2 ^ 52 +
      2 ^ 64 * (w1.toNat / 2 ^ 12 + (w2.toNat % 2 ^ 12) * 2 ^ 52 +
        2 ^ 64 * (w2.toNat / 2 ^ 12 + (w3.toNat % 2 ^ 12) * 2 ^ 52 +
          2 ^ 64 * (w3.toNat / 2 ^ 12)))) + w0.toNat % 2 ^ 12 := by
    dsimp only [x]
    have hsplit : ∀ n : Nat, 2 ^ 64 * n = 2 ^ 12 * ((n % 2 ^ 12) * 2 ^ 52 + 2 ^ 64 * (n / 2 ^ 12)) := fun n => by
      have hd := Nat.div_add_mod n (2 ^ 12)
      calc 2 ^ 64 * n = 2 ^ 64 * (2 ^ 12 * (n / 2 ^ 12) + n % 2 ^ 12) := by rw [hd]
        _ = 2 ^ 12 * (2 ^ 64 * (n / 2 ^ 12)) + (2 ^ 12 * 2 ^ 52) * (n % 2 ^ 12) := by rw [Nat.mul_add, ← hpow]; ring
        _ = 2 ^ 12 * ((n % 2 ^ 12) * 2 ^ 52 + 2 ^ 64 * (n / 2 ^ 12)) := by ring
    have h0 : w0.toNat = 2 ^ 12 * (w0.toNat / 2 ^ 12) + w0.toNat % 2 ^ 12 := (Nat.div_add_mod w0.toNat (2 ^ 12)).symm
    calc w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat))
        = w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 64 * (2 ^ 64 * w2.toNat) + 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * w3.toNat)) := by ring
      _ = w0.toNat +
          2 ^ 12 * ((w1.toNat % 2 ^ 12) * 2 ^ 52 + 2 ^ 64 * (w1.toNat / 2 ^ 12)) +
          2 ^ 64 * (2 ^ 12 * ((w2.toNat % 2 ^ 12) * 2 ^ 52 + 2 ^ 64 * (w2.toNat / 2 ^ 12))) +
          2 ^ 64 * (2 ^ 64 * (2 ^ 12 * ((w3.toNat % 2 ^ 12) * 2 ^ 52 + 2 ^ 64 * (w3.toNat / 2 ^ 12)))) := by
          rw [hsplit w1.toNat, hsplit w2.toNat, hsplit w3.toNat]
      _ = 2 ^ 12 * (w0.toNat / 2 ^ 12 + (w1.toNat % 2 ^ 12) * 2 ^ 52 +
            2 ^ 64 * (w1.toNat / 2 ^ 12 + (w2.toNat % 2 ^ 12) * 2 ^ 52 +
              2 ^ 64 * (w2.toNat / 2 ^ 12 + (w3.toNat % 2 ^ 12) * 2 ^ 52 +
                2 ^ 64 * (w3.toNat / 2 ^ 12)))) + w0.toNat % 2 ^ 12 := by linarith [h0]
  rw [hx_eq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hmod0, Nat.add_zero]

private theorem getU_4_eq (s : State) (base : Nat) :
    getU s base 4 = (rdW s base).toNat +
      2 ^ 64 * ((rdW s (base + 8)).toNat +
        2 ^ 64 * ((rdW s (base + 16)).toNat +
          2 ^ 64 * (rdW s (base + 24)).toNat)) := by
  simp only [getU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             Nat.mul_zero, Nat.add_zero, pow_zero, mul_one]
  have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have h192 : 2 ^ 192 = 2 ^ 64 * (2 ^ 64 * 2 ^ 64) := by rw [← pow_add, ← pow_add]
  simp only [show 8 * 1 = 8 from rfl, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl,
             show 64 * 1 = 64 from rfl, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
             h128, h192]
  ring

theorem getU_of_mem_eq {s1 s2 : State} {base L : Nat} (h : s1.mem = s2.mem) :
    getU s1 base L = getU s2 base L := by
  unfold getU
  exact Finset.sum_congr rfl fun j _ => by rw [rdW_of_mem_eq h]

private theorem isCalleeSaved_of_isSReg {r : Reg} (h : IsSReg r) : IsCalleeSaved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IsCalleeSaved]

private theorem isNotLeafTemp_of_isSReg {r : Reg} (h : IsSReg r) : IsNotLeafTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IsNotLeafTemp]

theorem bv64_ult_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact decide_eq_true hab

private theorem getU_8_hi4 (s : State) (base : Nat) :
    getU s (base + 24) 4 = (getU s base 8 / 2 ^ 192) % 2 ^ 256 := by
  have h1 : getU s base 8 = getU s base 3 + 2 ^ 192 * getU s (base + 24) 5 := by
    have := getU_split s base 3 5
    simpa only [show 3 + 5 = 8 from rfl, show 8 * 3 = 24 from rfl, show 64 * 3 = 192 from rfl] using this
  have h2 : getU s (base + 24) 5 = getU s (base + 24) 4 + 2 ^ 256 * getU s (base + 56) 1 := by
    have := getU_split s (base + 24) 4 1
    simpa only [show 4 + 1 = 5 from rfl, show base + 24 + 8 * 4 = base + 56 by omega,
                show 64 * 4 = 256 from rfl] using this
  have hlt3 : getU s base 3 < 2 ^ 192 := by
    simpa only [show 64 * 3 = 192 from rfl] using getU_lt s base 3
  have hlt4 : getU s (base + 24) 4 < 2 ^ 256 := by
    simpa only [show 64 * 4 = 256 from rfl] using getU_lt s (base + 24) 4
  have hdiv : (getU s base 3 + 2 ^ 192 * getU s (base + 24) 5) / 2 ^ 192 = getU s (base + 24) 5 := by
    rw [Nat.add_comm (getU s base 3), Nat.mul_add_div (Nat.two_pow_pos 192), Nat.div_eq_of_lt hlt3, Nat.add_zero]
  have hmod : (getU s (base + 24) 4 + 2 ^ 256 * getU s (base + 56) 1) % 2 ^ 256 = getU s (base + 24) 4 := by
    rw [Nat.add_comm (getU s (base + 24) 4), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt4]
  rw [h1, hdiv, h2, hmod]

-- =====================================================================
-- 2. `as18_get_base` (`1925..1934`) & `call_as18_get_base`
-- =====================================================================

/-- Certifies `as18_get_base` (`1925..1934`): sets `x28 = al.as18Base`, preserves `mem`
and all registers except `x28, x31`, and returns to `x30` in `10` steps / `12` cycles. -/
theorem run_as18_get_base {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State} {ret : Nat}
    (hk1 : 1 ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_get_base))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs al.bl.lay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 10 12 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧
      sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
      (∀ r, r ≠ .x28 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  have hkN := al.bl.lay.hkN
  obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_addi_neg1_ex (regions := regions) (s := s)
    (idx := 1925) (rd := .x31) (rs1 := .x8) (a := k)
    (by omega) hpc dec_1925 hregs.hx8 hk1 (by unfold FP_N at hkN; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_mul_nat_ex (regions := regions) (s := s1)
    (idx := 1926) (rd := .x28) (rs1 := .x8) (rs2 := .x31) (a := k) (b := k - 1)
    (by omega) hpc1 dec_1926 ((hr1 .x8 (by decide)).trans hregs.hx8) hx31_1 (by decide)
  have hkk1_lt : k * (k - 1) < 2 ^ 64 := by
    have hle : k ≤ 64 := hkN
    have hmul : k * (k - 1) ≤ 64 * 64 := Nat.mul_le_mul hle (by omega)
    omega
  obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_srli1_nat_ex (regions := regions) (s := s2)
    (idx := 1927) (rd := .x28) (rs1 := .x28) (a := k * (k - 1))
    (by omega) hpc2 dec_1927 hx28_2 hkk1_lt (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_li_nat_ex (regions := regions) (s := s3)
    (idx := 1928) (rd := .x31) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc3 dec_1928 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4)
    (idx := 1929) (rd := .x28) (rs1 := .x28) (rs2 := .x31)
    (a := k * (k - 1) / 2) (b := 8 * FP_L_MU)
    (by omega) hpc4 dec_1929 ((hr4 .x28 (by decide)).trans hx28_3) hx31_4 (by decide)
  have hx26_5 : s5.getReg .x26 = BitVec.ofNat 64 al.bl.lay.muBase :=
    (hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1930) (rd := .x28) (rs1 := .x26) (rs2 := .x28)
    (a := al.bl.lay.muBase) (b := k * (k - 1) / 2 * (8 * FP_L_MU))
    (by omega) hpc5 dec_1930 hx26_5 hx28_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_lui_ex (regions := regions) (s := s6)
    (idx := 1931) (rd := .x31) (imm := (2 : BitVec 20)) (val := BitVec.ofNat 64 8192)
    (by omega) hpc6 dec_1931 (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx31_8, hr8⟩ := step_addi_bv_ex (regions := regions) (s := s7)
    (idx := 1932) (rd := .x31) (rs1 := .x31) (off := (2912 : BitVec 12)) (v1 := BitVec.ofNat 64 8192)
    (by omega) hpc7 dec_1932 (by decide) hx31_7
  have hx31_8_nat : s8.getReg .x31 = BitVec.ofNat 64 (8 * BKZ_EXTRA_WORDS) := by
    rw [hx31_8]; decide
  have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 al.bl.lay.sbEnd :=
    (hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6)
  obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_add_nat_ex (regions := regions) (s := s8)
    (idx := 1933) (rd := .x28) (rs1 := .x28) (rs2 := .x31)
    (a := al.bl.lay.sbEnd) (b := 8 * BKZ_EXTRA_WORDS)
    (by omega) hpc8 dec_1933 hx28_8 hx31_8_nat (by decide)
  have hx30_9 : s9.getReg .x30 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans
      ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans
        ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30))))))))
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_ret_reg_ex (regions := regions) (s := s9)
    (idx := 1934) (rs1 := .x30) (target := ret)
    (by omega) hpc9 dec_1934 hx30_9 hret
  have hrun := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
    (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
  refine ⟨s10, hrun.mono (by omega) (by omega), hpc10,
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))),
    (hr10 .x28).trans hx28_9, fun r h28 h31 => ?_⟩
  exact (hr10 r).trans ((hr9 r h28).trans ((hr8 r h31).trans ((hr7 r h31).trans
    ((hr6 r h28).trans ((hr5 r h28).trans ((hr4 r h31).trans
      ((hr3 r h28).trans ((hr2 r h28).trans (hr1 r h31)))))))))

/-- Single-call wrapper for `JAL x30, lbl_as18_get_base` at `idx` (`11` steps / `13` cycles). -/
theorem call_as18_get_base {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State} {idx : Nat} {off : BitVec 21}
    (hk1 : 1 ≤ k) (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x30 off)))
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * lbl_as18_get_base))
    (hregs : FPRegs al.bl.lay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 11 13 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      sf.mem = s.mem ∧
      sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
      (∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := idx) (rd := .x30) (target := lbl_as18_get_base) (off := off)
    hidx hpc hdec htgt (by decide)
  have hregs1 : FPRegs al.bl.lay s1 := FPRegs.of_sregs (fun r hr => hr1 r (by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := run_as18_get_base al hk1 (by omega) hpc1 hx30_1 hregs1
  exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by omega) (by omega),
    hpc2, hm2.trans hm1, hx28_2, fun r h28 h30 h31 => (hr2 r h28 h31).trans (hr1 r h30)⟩

theorem fpRegs_of_as18_get_base {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (hr : ∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r)
    (hregs : FPRegs lay s) : FPRegs lay s' :=
  FPRegs.of_sregs (fun r h => hr r
    (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hregs

-- =====================================================================
-- 3. `as18_exp192` (`1935..2035`): Taylor Loop + Squaring Loop + Entry
-- =====================================================================

/-- Memory region modified by the loops inside `as18_exp192`: `expBuf[4..28]` plus `sb` scratch. -/
def Exp192LoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  InRange a (al.expBufAddr 4) (al.expBufAddr 29) ∨
  (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

/-- Memory region modified by `as18_exp192`: `expBuf[4..29]` plus `sb` scratch. -/
def Exp192Mod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  InRange a (al.expBufAddr 4) (al.expBufAddr 30) ∨
  (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

private theorem exp192LoopMod_subset {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : Exp192LoopMod al a) : Exp192Mod al a := by
  rcases h with h1 | h2
  · left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
  · right; exact h2

private theorem memOnlyIn_to_exp192LoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s1 s2 : State} {lo hi : Nat}
    (h : MemOnlyIn s1 s2 lo hi) (hlo : al.expBufAddr 4 ≤ lo) (hhi : hi ≤ al.expBufAddr 29) :
    MemExcept s1 s2 (Exp192LoopMod al) := fun a ha hnot =>
  h a ha (by by_contra h'; push_neg at h'; exact hnot (Or.inl ⟨by omega, by omega⟩))

def cyExpTayIter : Nat := 32000
def cyExpSqIter : Nat := 600
def cyExp192 : Nat := 20 * cyExpTayIter + 12 * cyExpSqIter + 200

private theorem sb_le_as18Base {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) :
    al.bl.lay.sb + 256 ≤ al.as18Base := by
  have h := al.bl.lay.sbEnd_eq
  unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS at *
  omega

private theorem expBuf_addr_eq {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (w : Nat) :
    al.as18Base + (OFF_AS18_EXP_BUF + 8 * w) = al.expBufAddr w := by
  unfold AS18Layout.expBufAddr; omega

/-- Taylor loop (`1968..2003`): runs `rem` iterations starting from `j = 21 - rem`,
computing `expTaylorLoop 192 y rem term acc` in `expBuf[12..15]`. -/
private theorem run_exp_tay_lp {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (hk1 : 1 ≤ k) (y : Nat) (hy : y ≤ 2 ^ 192) :
    ∀ (rem : Nat), rem ≤ 20 →
    ∀ (term acc : Nat) (s : State),
      term ≤ 2 ^ 192 →
      (if (21 - rem) % 2 = 1 then term ≤ acc ∧ acc ≤ 2 ^ 192 else acc + term ≤ 2 ^ 192) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exp_tay_lp) →
      FPRegs al.bl.lay s →
      rdW s (al.expBufAddr 28) = BitVec.ofNat 64 (21 - rem) →
      getU s (al.expBufAddr 4) 4 = y →
      getU s (al.expBufAddr 8) 4 = term →
      getU s (al.expBufAddr 12) 4 = acc →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyExpTayIter + 20) (rem * cyExpTayIter + 20) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exp_tay_done) ∧
        FPRegs al.bl.lay sf ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        MemExcept s sf (Exp192LoopMod al) ∧
        getU sf (al.expBufAddr 12) 4 = expTaylorLoop 192 y rem term acc := by
  have hsb := sb_le_as18Base al
  have hlt64 := al.has18_lt
  have hhdr := al.bl.lay.hdr_ok
  have hsb_ok := al.bl.lay.hsb_lt
  have hw28 := al.expBuf_ok (off := 28) (n := 1) (by omega)
  have hw28_w : WordOk regions (al.expBufAddr 28) true := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hw28.word (i := 0) (by decide)
  have hbuf_y := (al.expBuf_ok (off := 4) (n := 4) (by omega)).toRead
  have hbuf_t := al.expBuf_ok (off := 8) (n := 4) (by omega)
  have hbuf_a := al.expBuf_ok (off := 12) (n := 4) (by omega)
  have hbuf_p := al.expBuf_ok (off := 16) (n := 8) (by omega)
  have hbuf_p3 := (al.expBuf_ok (off := 19) (n := 4) (by omega)).toRead
  have hbuf_rem := al.expBuf_ok (off := 24) (n := 2) (by omega)
  have hbuf_j := hw28.toRead
  intro rem
  induction rem with
  | zero =>
    intro _ term acc s _ _ hpc hregs hj _ _ hacc
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 1968) (by omega) hpc dec_1968
      (pc_jal_bwd (idx := 1968) (off := 2096980) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1969) (addr := al.expBufAddr 28) (by omega) hpc1 dec_1969
      (by rw [hx28_1, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
      (idx := 1970) (rd := .x6) (rd_nat := 21) (by omega) hpc2 dec_1970 (by decide) (by decide) (by decide)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 21 := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hj]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bgeu_ex (regions := regions) (s := s3)
      (idx := 1971) (target := lbl_exp_tay_done) (by omega) hpc3 dec_1971
      (by dsimp only [execInstrBr]; rw [hx5_3, hx6_3, hpc3]; simp [lbl_exp_tay_done, signExtend13])
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r h => (hr4 r).trans ((hr3 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr2 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))) hregs1
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hrun := ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
    exact ⟨s4, hrun.mono (by omega) (by omega), hpc4, hregs4,
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)),
      MemExcept.of_mem_eq hmeq _, by rw [getU_of_mem_eq hmeq, hacc]; rfl⟩
  | succ rem ih =>
    intro hrem term acc s hterm hinv hpc hregs hj hy_mem ht_mem ha_mem
    set j := 21 - (rem + 1)
    have hj_pos : 1 ≤ j := by omega
    have hj_lt21 : j < 21 := by omega
    have hacc_le : acc ≤ 2 ^ 192 := by
      by_cases hodd : j % 2 = 1
      · rw [if_pos hodd] at hinv; exact hinv.2
      · rw [if_neg hodd] at hinv; omega
    -- 1968..1971: check j < 21 (branch not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 1968) (by omega) hpc dec_1968
      (pc_jal_bwd (idx := 1968) (off := 2096980) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1969) (addr := al.expBufAddr 28) (by omega) hpc1 dec_1969
      (by rw [hx28_1, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
      (idx := 1970) (rd := .x6) (rd_nat := 21) (by omega) hpc2 dec_1970 (by decide) (by decide) (by decide)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 j := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hj]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bgeu_ex (regions := regions) (s := s3)
      (idx := 1971) (target := 1972) (by omega) hpc3 dec_1971
      (by dsimp only [execInstrBr]; rw [hx5_3, hx6_3, bv64_ult_of_lt hj_lt21 (by omega), hpc3, pc_add4]; rfl)
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r h => (hr4 r).trans ((hr3 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr2 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))) hregs1
    -- 1972..1977: bi_mul_u(expBuf[16..23], expBuf[8..11], expBuf[4..7], 4, sb)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_addi_nat_ex (regions := regions) (s := s4)
      (idx := 1972) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1536) (by omega) hpc4 dec_1972 hx28_4 (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
      (idx := 1973) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1472) (by omega) hpc5 dec_1973 ((hr5 .x28 (by decide)).trans hx28_4) (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
      (idx := 1974) (rd := .x12) (rs1 := .x28) (a := al.as18Base) (off := 1440) (by omega) hpc6 dec_1974 ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)) (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx13_8, hr8⟩ := step_li_nat_ex (regions := regions) (s := s7)
      (idx := 1975) (rd := .x13) (rd_nat := 4) (by omega) hpc7 dec_1975 (by decide) (by decide) (by decide)
    have hx9_8 : s8.getReg .x9 = BitVec.ofNat 64 FP_L_W :=
      (hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hregs4.hx9)))
    obtain ⟨s9, r9, hpc9, hm9, hx14_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
      (idx := 1976) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc8 dec_1976 hx9_8 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (s := s9)
      (idx := 1977) (rd := .x1) (target := lbl_bi_mul_u) (off := (2090140 : BitVec 21)) (by omega) hpc9 dec_1977
      (pc_jal_bwd (idx := 1977) (off := 2090140) (target := 224) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm10_s : s10.mem = s.mem :=
      hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))
    have hregs10 : FPRegs al.bl.lay s10 :=
      FPRegs.of_sregs (fun r h => (hr10 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr9 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr8 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hr7 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hr6 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                (hr5 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))))) hregs4
    obtain ⟨s11, r11, hpc11, hr11, hmem11, hmul11, _, _⟩ := run_bi_mul_u
      (regions := regions) (s := s10) (dst := al.expBufAddr 16) (pa := al.expBufAddr 8)
      (pb := al.expBufAddr 4) (L := 4) (sb := al.bl.lay.sb) (ret := 1978)
      hbuf_p hbuf_t.toRead hbuf_y hhdr
      (Or.inr (by unfold AS18Layout.expBufAddr; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (by decide) (by omega) hpc10 hx1_10
      (by rw [(hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5))))]; congr 1)
      (by rw [(hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans hx11_6)))]; congr 1)
      (by rw [(hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans hx12_7))]; congr 1)
      ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans hx13_8))
      hregs10.hx21
    have hregs11 : FPRegs al.bl.lay s11 := FPRegs.of_sregs (fun r hr => hr11 r (isCalleeSaved_of_isSReg hr)) hregs10
    have hmem11_exp : MemExcept s s11 (Exp192LoopMod al) :=
      (MemExcept.of_mem_eq hm10_s _).trans (hmem11.mono fun a ha => by
        rcases ha with h1 | h2
        · left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
        · right; unfold MulHdr at h2; rcases h2 with h2 | h2 <;> (unfold InRange at *; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
    have hp3_11 : getU s11 (al.expBufAddr 19) 4 = term * y / 2 ^ 192 := by
      have heq := getU_8_hi4 s11 (al.expBufAddr 16)
      have haddr : al.expBufAddr 16 + 24 = al.expBufAddr 19 := by unfold AS18Layout.expBufAddr; omega
      rw [haddr, hmul11, getU_of_mem_eq hm10_s, ht_mem, getU_of_mem_eq hm10_s, hy_mem] at heq
      have hlt : term * y / 2 ^ 192 < 2 ^ 256 := by
        have h1 : term * y ≤ 2 ^ 192 * 2 ^ 192 := Nat.mul_le_mul hterm hy
        have h2 : 2 ^ 192 * 2 ^ 192 = 2 ^ 192 * 2 ^ 192 := rfl
        have h3 : term * y / 2 ^ 192 ≤ 2 ^ 192 := by
          rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos 192)]; omega
        have h4 : 2 ^ 192 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
        omega
      rw [Nat.mod_eq_of_lt hlt] at heq; exact heq
    -- 1978..1986: bi_div_u(expBuf[8..11], expBuf[24..25], expBuf[19..22], expBuf[28], M=4, L=1, sb)
    obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := call_as18_get_base al hk1 (idx := 1978) (by omega) hpc11 dec_1978
      (pc_jal_bwd (idx := 1978) (off := 2096940) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs11
    have hregs12 := fpRegs_of_as18_get_base hr12 hregs11
    obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
      (idx := 1979) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1472) (by omega) hpc12 dec_1979 hx28_12 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx11_14, hr14⟩ := step_addi_nat_ex (regions := regions) (s := s13)
      (idx := 1980) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1600) (by omega) hpc13 dec_1980 ((hr13 .x28 (by decide)).trans hx28_12) (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_addi_nat_ex (regions := regions) (s := s14)
      (idx := 1981) (rd := .x12) (rs1 := .x28) (a := al.as18Base) (off := 1560) (by omega) hpc14 dec_1981 ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans hx28_12)) (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx13_16, hr16⟩ := step_addi_nat_ex (regions := regions) (s := s15)
      (idx := 1982) (rd := .x13) (rs1 := .x28) (a := al.as18Base) (off := 1632) (by omega) hpc15 dec_1982 ((hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans hx28_12))) (by decide) (by decide) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx14_17, hr17⟩ := step_li_nat_ex (regions := regions) (s := s16)
      (idx := 1983) (rd := .x14) (rd_nat := 4) (by omega) hpc16 dec_1983 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_li_nat_ex (regions := regions) (s := s17)
      (idx := 1984) (rd := .x15) (rd_nat := 1) (by omega) hpc17 dec_1984 (by decide) (by decide) (by decide)
    have hregs18 : FPRegs al.bl.lay s18 :=
      FPRegs.of_sregs (fun r h => (hr18 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr17 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr16 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hr15 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hr14 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                (hr13 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))))) hregs12
    obtain ⟨s19, r19, hpc19, hm19, hx16_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
      (idx := 1985) (rd := .x16) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc18 dec_1985 hregs18.hx9 (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (s := s19)
      (idx := 1986) (rd := .x1) (target := lbl_bi_div_u) (off := (2090556 : BitVec 21)) (by omega) hpc19 dec_1986
      (pc_jal_bwd (idx := 1986) (off := 2090556) (target := 337) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_11 : s20.mem = s11.mem :=
      hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12)))))))
    have hregs20 : FPRegs al.bl.lay s20 :=
      FPRegs.of_sregs (fun r h => (hr20 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr19 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) hregs18
    have hj_20 : rdW s20 (al.expBufAddr 28) = BitVec.ofNat 64 j := by
      rw [rdW_of_mem_eq hm20_11, hmem11 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h1 | h2)
            · unfold InRange AS18Layout.expBufAddr at h1; omega
            · unfold MulHdr InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega),
        rdW_of_mem_eq hm10_s, hj]
    have hj_getU20 : getU s20 (al.expBufAddr 28) 1 = j := by
      simp only [getU, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, pow_zero, mul_one, hj_20, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s21, r21, hpc21, hr21, _, hmem21, hdiv21, _⟩ := run_bi_div_u
      (regions := regions) (s := s20) (pq := al.expBufAddr 8) (pr := al.expBufAddr 24)
      (pa := al.expBufAddr 19) (pb := al.expBufAddr 28) (sb := al.bl.lay.sb) (M := 4) (L := 1) (ret := 1987)
      hbuf_t hbuf_rem hbuf_p3 hbuf_j hhdr
      (Or.inl (by unfold AS18Layout.expBufAddr; omega))
      (Or.inl (by unfold AS18Layout.expBufAddr; omega))
      (Or.inl (by unfold AS18Layout.expBufAddr; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr; omega))
      (Or.inl (by unfold AS18Layout.expBufAddr; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hj_getU20]; omega) (by omega) hpc20 hx1_20
      (by rw [(hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13))))))]; congr 1)
      (by rw [(hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans hx11_14)))))]; congr 1)
      (by rw [(hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans ((hr17 .x12 (by decide)).trans ((hr16 .x12 (by decide)).trans hx12_15))))]; congr 1)
      (by rw [(hr20 .x13 (by decide)).trans ((hr19 .x13 (by decide)).trans ((hr18 .x13 (by decide)).trans ((hr17 .x13 (by decide)).trans hx13_16)))]; congr 1)
      ((hr20 .x14 (by decide)).trans ((hr19 .x14 (by decide)).trans ((hr18 .x14 (by decide)).trans hx14_17)))
      ((hr20 .x15 (by decide)).trans ((hr19 .x15 (by decide)).trans hx15_18))
      hregs20.hx21
    have hregs21 : FPRegs al.bl.lay s21 := FPRegs.of_sregs (fun r hr => hr21 r (isCalleeSaved_of_isSReg hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hregs20
    have hmem21_exp : MemExcept s s21 (Exp192LoopMod al) :=
      hmem11_exp.trans ((MemExcept.of_mem_eq hm20_11 _).trans (hmem21.mono fun a ha => by
        rcases ha with h1 | h2 | h3 | h4
        · left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
        · left; unfold InRange AS18Layout.expBufAddr at h2 ⊢; omega
        · right; unfold InRange; omega
        · right; unfold InRange at h4 ⊢; omega))
    set term' := (term * y / 2 ^ 192) / j
    have hterm'_21 : getU s21 (al.expBufAddr 8) 4 = term' := by
      rw [hdiv21, getU_of_mem_eq hm20_11, hp3_11, hj_getU20]
    have hacc_21 : getU s21 (al.expBufAddr 12) 4 = acc := by
      rw [hmem21.getU_eq hbuf_a.lt_pow64 (fun w hw h => by
        rcases h with h1 | h2 | h3 | h4
        · unfold InRange AS18Layout.expBufAddr at h1; omega
        · unfold InRange AS18Layout.expBufAddr at h2; omega
        · unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h3; omega
        · unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h4; omega)]
      rw [getU_of_mem_eq hm20_11, hmem11.getU_eq hbuf_a.lt_pow64 (fun w hw h => by
        rcases h with h1 | h2
        · unfold InRange AS18Layout.expBufAddr at h1; omega
        · unfold MulHdr InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega)]
      rw [getU_of_mem_eq hm10_s, ha_mem]
    have hj_21 : rdW s21 (al.expBufAddr 28) = BitVec.ofNat 64 j := by
      rw [hmem21 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h1 | h2 | h3 | h4)
            · unfold InRange AS18Layout.expBufAddr at h1; omega
            · unfold InRange AS18Layout.expBufAddr at h2; omega
            · unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h3; omega
            · unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h4; omega), hj_20]
    -- 1987..1997: acc := if j % 2 = 1 then acc - term' else acc + term'
    obtain ⟨s22, r22, hpc22, hm22, hx28_22, hr22⟩ := call_as18_get_base al hk1 (idx := 1987) (by omega) hpc21 dec_1987
      (pc_jal_bwd (idx := 1987) (off := 2096904) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs21
    have hregs22 := fpRegs_of_as18_get_base hr22 hregs21
    obtain ⟨s23, r23, hpc23, hm23, hx5_23, hr23⟩ := step_ld_ex (regions := regions) (s := s22)
      (idx := 1988) (addr := al.expBufAddr 28) (by omega) hpc22 dec_1988
      (by rw [hx28_22, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_andi_bv_ex (regions := regions) (s := s23)
      (idx := 1989) (rd := .x6) (rs1 := .x5) (imm := (1 : BitVec 12)) (v1 := BitVec.ofNat 64 j)
      (by omega) hpc23 dec_1989 (by decide) (by rw [hx5_23, rdW_of_mem_eq hm22, hj_21])
    have hx6_24_mod : s24.getReg .x6 = BitVec.ofNat 64 (j % 2) := by
      rw [hx6_24]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, signExtend12]
      rw [show ((1 : BitVec 12).signExtend 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.and_one_is_mod,
          Nat.mod_eq_of_lt (by omega : j % 2 < 2 ^ 64)]
    have hx28_24 : s24.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans hx28_22)
    obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_addi_nat_ex (regions := regions) (s := s24)
      (idx := 1990) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1504) (by omega) hpc24 dec_1990 hx28_24 (by decide) (by decide) (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx11_26, hr26⟩ := step_addi_nat_ex (regions := regions) (s := s25)
      (idx := 1991) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1504) (by omega) hpc25 dec_1991 ((hr25 .x28 (by decide)).trans hx28_24) (by decide) (by decide) (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_addi_nat_ex (regions := regions) (s := s26)
      (idx := 1992) (rd := .x12) (rs1 := .x28) (a := al.as18Base) (off := 1472) (by omega) hpc26 dec_1992 ((hr26 .x28 (by decide)).trans ((hr25 .x28 (by decide)).trans hx28_24)) (by decide) (by decide) (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx13_28, hr28⟩ := step_li_nat_ex (regions := regions) (s := s27)
      (idx := 1993) (rd := .x13) (rd_nat := 4) (by omega) hpc27 dec_1993 (by decide) (by decide) (by decide)
    have hm28_21 : s28.mem = s21.mem :=
      hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans (hm23.trans hm22)))))
    have hregs28 : FPRegs al.bl.lay s28 :=
      FPRegs.of_sregs (fun r h => (hr28 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr27 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr26 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hr25 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hr24 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                (hr23 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))))) hregs22
    have hx6_28 : s28.getReg .x6 = BitVec.ofNat 64 (j % 2) :=
      (hr28 .x6 (by decide)).trans ((hr27 .x6 (by decide)).trans ((hr26 .x6 (by decide)).trans ((hr25 .x6 (by decide)).trans hx6_24_mod)))
    have hx10_28 : s28.getReg .x10 = BitVec.ofNat 64 (al.expBufAddr 12) :=
      (hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans ((hr26 .x10 (by decide)).trans hx10_25))
    have hx11_28 : s28.getReg .x11 = BitVec.ofNat 64 (al.expBufAddr 12) :=
      (hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans hx11_26)
    have hx12_28 : s28.getReg .x12 = BitVec.ofNat 64 (al.expBufAddr 8) :=
      (hr28 .x12 (by decide)).trans hx12_27
    -- Branch on j % 2 == 0: odd -> bi_sub (1995), even -> bi_add (1997)
    set acc' := if j % 2 = 1 then acc - term' else acc + term'
    have hterm'_le_term : term' ≤ term := by
      have h1 : term * y ≤ term * 2 ^ 192 := Nat.mul_le_mul_left term hy
      have h2 : term * y / 2 ^ 192 ≤ term := by
        rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos 192)]; omega
      exact (Nat.div_le_self _ _).trans h2
    have hterm'_le : term' ≤ 2 ^ 192 := hterm'_le_term.trans hterm
    have hbranch : ∃ s32 : State, GuardedRunsLe regions s28 s32 100 100 ∧
        s32.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exp_tay_next) ∧
        FPRegs al.bl.lay s32 ∧
        MemExcept s28 s32 (Exp192LoopMod al) ∧
        getU s32 (al.expBufAddr 12) 4 = acc' ∧
        getU s32 (al.expBufAddr 8) 4 = term' ∧
        getU s32 (al.expBufAddr 4) 4 = y ∧
        rdW s32 (al.expBufAddr 28) = BitVec.ofNat 64 j := by
      by_cases hodd : j % 2 = 1
      · -- Odd j: branch not taken -> 1995 (bi_sub) -> 1996 (jal exp_tay_next)
        obtain ⟨s29, r29, hpc29, hm29, hr29⟩ := step_beq_ex (regions := regions) (s := s28)
          (idx := 1994) (target := 1995) (by omega) hpc28 dec_1994
          (by dsimp only [execInstrBr]; rw [hx6_28, hodd, (show s28.getReg .x0 = 0#64 from rfl), hpc28, pc_add4]; simp)
        obtain ⟨s30, r30, hpc30, hm30, hx1_30, hr30⟩ := step_jal_ex (regions := regions) (s := s29)
          (idx := 1995) (rd := .x1) (target := lbl_bi_sub) (off := (2089776 : BitVec 21)) (by omega) hpc29 dec_1995
          (pc_jal_bwd (idx := 1995) (off := 2089776) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm30_28 : s30.mem = s28.mem := hm30.trans hm29
        have hregs30 : FPRegs al.bl.lay s30 :=
          FPRegs.of_sregs (fun r h => (hr30 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hr29 r)) hregs28
        obtain ⟨s31, r31, hpc31, hr31, hmem31, hsub31⟩ := run_bi_sub
          (regions := regions) (s := s30) (dst := al.expBufAddr 12) (pa := al.expBufAddr 12)
          (pb := al.expBufAddr 8) (L := 4) (ret := 1996)
          hbuf_a hbuf_a.toRead hbuf_t.toRead
          (Or.inl rfl) (Or.inr (Or.inr (by unfold AS18Layout.expBufAddr; omega)))
          (by decide) (by omega) hpc30 hx1_30
          (by rw [(hr30 .x10 (by decide)).trans ((hr29 .x10).trans hx10_28)])
          (by rw [(hr30 .x11 (by decide)).trans ((hr29 .x11).trans hx11_28)])
          (by rw [(hr30 .x12 (by decide)).trans ((hr29 .x12).trans hx12_28)])
          ((hr30 .x13 (by decide)).trans ((hr29 .x13).trans hx13_28))
        have hregs31 : FPRegs al.bl.lay s31 := FPRegs.of_sregs (fun r h => hr31 r (isNotLeafTemp_of_isSReg h)) hregs30
        obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (s := s31)
          (idx := 1996) (target := lbl_exp_tay_next) (off := (8 : BitVec 21)) (by omega) hpc31 dec_1996
          (pc_jal_fwd (idx := 1996) (off := 8) (target := 1998) (by decide) (by omega))
        have hregs32 : FPRegs al.bl.lay s32 := FPRegs.of_sregs (fun r _ => hr32 r) hregs31
        have hmem32_28 : MemExcept s28 s32 (Exp192LoopMod al) :=
          (MemExcept.of_mem_eq hm30_28 _).trans
            ((memOnlyIn_to_exp192LoopMod al hmem31 (by unfold AS18Layout.expBufAddr; omega) (by unfold AS18Layout.expBufAddr; omega)).trans
              (MemExcept.of_mem_eq hm32 _))
        have hacc32 : getU s32 (al.expBufAddr 12) 4 = acc' := by
          rw [getU_of_mem_eq hm32]
          rw [getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21, hacc_21,
              getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21, hterm'_21] at hsub31
          dsimp only [acc']; rw [if_pos hodd]
          have hle_sub : term' ≤ acc := by
            rw [if_pos hodd] at hinv; exact hterm'_le_term.trans hinv.1
          have hlt256 : acc - term' < 2 ^ 256 := by
            have : 2 ^ 192 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide); omega
          have hlt31 : getU s31 (al.expBufAddr 12) 4 < 2 ^ 256 := by
            simpa only [show 64 * 4 = 256 from rfl] using getU_lt s31 (al.expBufAddr 12) 4
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub31
          set M256 : Int := ((2 ^ 256 : Nat) : Int)
          have hMpos : (0 : Int) < M256 := by dsimp only [M256]; exact_mod_cast Nat.two_pow_pos 256
          have hdiff : (getU s31 (al.expBufAddr 12) 4 : Int) - ((acc - term' : Nat) : Int) = M256 * q := by
            rw [Nat.cast_sub hle_sub]; simpa only [M256, show 64 * 4 = 256 from rfl, Nat.cast_pow, Nat.cast_ofNat] using hq
          have hlt1 : (getU s31 (al.expBufAddr 12) 4 : Int) < M256 := by dsimp only [M256]; exact_mod_cast hlt31
          have hlt2 : ((acc - term' : Nat) : Int) < M256 := by dsimp only [M256]; exact_mod_cast hlt256
          have hq0 : q = 0 := by
            by_contra hne
            have hcases : 1 ≤ q ∨ q ≤ -1 := by omega
            rcases hcases with hge | hle
            · have := Int.mul_le_mul_of_nonneg_left hge hMpos.le; omega
            · have := Int.mul_le_mul_of_nonneg_left hle hMpos.le; omega
          have : (getU s31 (al.expBufAddr 12) 4 : Int) = ((acc - term' : Nat) : Int) := by rw [hq0, mul_zero] at hdiff; omega
          exact_mod_cast this
        have hrun := (((GuardedRunsLe.of_exact r29).thenDo (GuardedRunsLe.of_exact r30)).thenDo r31).thenDo (GuardedRunsLe.of_exact r32)
        exact ⟨s32, hrun.mono (by omega) (by omega), hpc32, hregs32, hmem32_28, hacc32,
          by rw [getU_of_mem_eq hm32, getU_of_rdW_eq (fun i hi => hmem31 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega)),
                 getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21, hterm'_21],
          by rw [getU_of_mem_eq hm32, getU_of_rdW_eq (fun i hi => hmem31 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega)),
                 getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21,
                 hmem21.getU_eq hbuf_y.lt_pow64 (fun w hw h => by
                   rcases h with h1 | h2 | h3 | h4
                   · unfold InRange AS18Layout.expBufAddr at h1; omega
                   · unfold InRange AS18Layout.expBufAddr at h2; omega
                   · unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h3; omega
                   · unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h4; omega),
                 getU_of_mem_eq hm20_11,
                 hmem11.getU_eq hbuf_y.lt_pow64 (fun w hw h => by
                   rcases h with h1 | h2
                   · unfold InRange AS18Layout.expBufAddr at h1; omega
                   · unfold MulHdr InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega),
                 getU_of_mem_eq hm10_s, hy_mem],
          by rw [rdW_of_mem_eq hm32, hmem31 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
                   (by unfold AS18Layout.expBufAddr; omega),
                 rdW_of_mem_eq hm30_28, rdW_of_mem_eq hm28_21, hj_21]⟩
      · -- Even j: branch taken -> 1997 (bi_add) -> 1998 (lbl_exp_tay_next)
        have heven : j % 2 = 0 := by omega
        obtain ⟨s29, r29, hpc29, hm29, hr29⟩ := step_beq_ex (regions := regions) (s := s28)
          (idx := 1994) (target := lbl_exp_tay_even) (by omega) hpc28 dec_1994
          (by dsimp only [execInstrBr]; rw [hx6_28, heven, (show s28.getReg .x0 = 0#64 from rfl), hpc28]; simp [lbl_exp_tay_even, signExtend13])
        obtain ⟨s30, r30, hpc30, hm30, hx1_30, hr30⟩ := step_jal_ex (regions := regions) (s := s29)
          (idx := 1997) (rd := .x1) (target := lbl_bi_add) (off := (2089696 : BitVec 21)) (by omega) hpc29 dec_1997
          (pc_jal_bwd (idx := 1997) (off := 2089696) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm30_28 : s30.mem = s28.mem := hm30.trans hm29
        have hregs30 : FPRegs al.bl.lay s30 :=
          FPRegs.of_sregs (fun r h => (hr30 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hr29 r)) hregs28
        obtain ⟨s31, r31, hpc31, hr31, hmem31, hadd31⟩ := run_bi_add
          (regions := regions) (s := s30) (dst := al.expBufAddr 12) (pa := al.expBufAddr 12)
          (pb := al.expBufAddr 8) (L := 4) (ret := 1998)
          hbuf_a hbuf_a.toRead hbuf_t.toRead
          (Or.inl rfl) (Or.inr (Or.inr (by unfold AS18Layout.expBufAddr; omega)))
          (by decide) (by omega) hpc30 hx1_30
          (by rw [(hr30 .x10 (by decide)).trans ((hr29 .x10).trans hx10_28)])
          (by rw [(hr30 .x11 (by decide)).trans ((hr29 .x11).trans hx11_28)])
          (by rw [(hr30 .x12 (by decide)).trans ((hr29 .x12).trans hx12_28)])
          ((hr30 .x13 (by decide)).trans ((hr29 .x13).trans hx13_28))
        have hregs31 : FPRegs al.bl.lay s31 := FPRegs.of_sregs (fun r h => hr31 r (isNotLeafTemp_of_isSReg h)) hregs30
        have hmem31_28 : MemExcept s28 s31 (Exp192LoopMod al) :=
          (MemExcept.of_mem_eq hm30_28 _).trans
            (memOnlyIn_to_exp192LoopMod al hmem31 (by unfold AS18Layout.expBufAddr; omega) (by unfold AS18Layout.expBufAddr; omega))
        have hacc31 : getU s31 (al.expBufAddr 12) 4 = acc' := by
          rw [hadd31, getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21, hacc_21,
              getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21, hterm'_21]
          dsimp only [acc']; rw [if_neg hodd]
          have hterm'_le : term' ≤ 2 ^ 192 := by
            have h1 : term * y ≤ 2 ^ 192 * 2 ^ 192 := Nat.mul_le_mul hterm hy
            have h2 : term * y / 2 ^ 192 ≤ 2 ^ 192 := by
              rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos 192)]; omega
            exact (Nat.div_le_self _ _).trans h2
          have hlt256 : acc + term' < 2 ^ 256 := by
            have h1 : 2 ^ 192 + 2 ^ 192 < 2 ^ 256 := by
              have : 2 ^ 193 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
              rw [pow_succ] at this; omega
            omega
          exact Nat.mod_eq_of_lt (by simpa only [show 64 * 4 = 256 from rfl] using hlt256)
        have hrun := ((GuardedRunsLe.of_exact r29).thenDo (GuardedRunsLe.of_exact r30)).thenDo r31
        exact ⟨s31, hrun.mono (by omega) (by omega), hpc31, hregs31, hmem31_28, hacc31,
          by rw [getU_of_rdW_eq (fun i hi => hmem31 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega)),
                 getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21, hterm'_21],
          by rw [getU_of_rdW_eq (fun i hi => hmem31 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega)),
                 getU_of_mem_eq hm30_28, getU_of_mem_eq hm28_21,
                 hmem21.getU_eq hbuf_y.lt_pow64 (fun w hw h => by
                   rcases h with h1 | h2 | h3 | h4
                   · unfold InRange AS18Layout.expBufAddr at h1; omega
                   · unfold InRange AS18Layout.expBufAddr at h2; omega
                   · unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h3; omega
                   · unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h4; omega),
                 getU_of_mem_eq hm20_11,
                 hmem11.getU_eq hbuf_y.lt_pow64 (fun w hw h => by
                   rcases h with h1 | h2
                   · unfold InRange AS18Layout.expBufAddr at h1; omega
                   · unfold MulHdr InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega),
                 getU_of_mem_eq hm10_s, hy_mem],
          by rw [hmem31 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
                   (by unfold AS18Layout.expBufAddr; omega),
                 rdW_of_mem_eq hm30_28, rdW_of_mem_eq hm28_21, hj_21]⟩
    -- 1998..2002: j += 1; jump back to lbl_exp_tay_lp (1968)
    obtain ⟨s32, r32, hpc32, hregs32, hmem32_28, hacc32, hterm32, hy32, hj32⟩ := hbranch
    obtain ⟨s33, r33, hpc33, hm33, hx28_33, hr33⟩ := call_as18_get_base al hk1 (idx := 1998) (by omega) hpc32 dec_1998
      (pc_jal_bwd (idx := 1998) (off := 2096860) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs32
    have hregs33 := fpRegs_of_as18_get_base hr33 hregs32
    obtain ⟨s34, r34, hpc34, hm34, hx5_34, hr34⟩ := step_ld_ex (regions := regions) (s := s33)
      (idx := 1999) (addr := al.expBufAddr 28) (by omega) hpc33 dec_1999
      (by rw [hx28_33, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s35, r35, hpc35, hm35, hx5_35, hr35⟩ := step_addi_nat_ex (regions := regions) (s := s34)
      (idx := 2000) (rd := .x5) (rs1 := .x5) (a := j) (off := 1) (by omega) hpc34 dec_2000
      (by rw [hx5_34, rdW_of_mem_eq hm33, hj32]) (by decide) (by decide) (by decide)
    obtain ⟨s36, r36, hpc36, hwr36, hfr36, hr36⟩ := step_sd_ex (regions := regions) (s := s35)
      (idx := 2001) (addr := al.expBufAddr 28) (by omega) hpc35 dec_2001
      (by rw [(hr35 .x28 (by decide)).trans ((hr34 .x28 (by decide)).trans hx28_33),
              show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.1 hw28_w.2.1 hw28_w.2.2
    obtain ⟨s37, r37, hpc37, hm37, hr37⟩ := step_j_ex (regions := regions) (s := s36)
      (idx := 2002) (target := lbl_exp_tay_lp) (off := (2097016 : BitVec 21)) (by omega) hpc36 dec_2002
      (pc_jal_bwd (idx := 2002) (off := 2097016) (target := 1968) (by decide) (by decide) (by omega) (by omega))
    have hregs37 : FPRegs al.bl.lay s37 :=
      FPRegs.of_sregs (fun r h => (hr37 r).trans ((hr36 r).trans ((hr35 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr34 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))) hregs33
    have hmem37_32 : MemExcept s32 s37 (Exp192LoopMod al) := by
      intro a ha hnot
      rw [rdW_of_mem_eq hm37, hfr36 a ha (fun heq => hnot (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))),
          rdW_of_mem_eq (hm35.trans (hm34.trans hm33))]
    have hinv' : if (21 - rem) % 2 = 1 then term' ≤ acc' ∧ acc' ≤ 2 ^ 192 else acc' + term' ≤ 2 ^ 192 := by
      dsimp only [acc']
      by_cases hodd : j % 2 = 1
      · have hne : (21 - rem) % 2 ≠ 1 := by omega
        rw [if_neg hne, if_pos hodd]
        rw [if_pos hodd] at hinv
        have : term' ≤ acc := hterm'_le_term.trans hinv.1
        omega
      · have hnext_odd : (21 - rem) % 2 = 1 := by omega
        rw [if_pos hnext_odd, if_neg hodd]
        rw [if_neg hodd] at hinv
        omega
    have hj_37 : rdW s37 (al.expBufAddr 28) = BitVec.ofNat 64 (21 - rem) := by
      rw [rdW_of_mem_eq hm37, hwr36, hx5_35, show j + 1 = 21 - rem by omega]
    have hy_37 : getU s37 (al.expBufAddr 4) 4 = y := by
      rw [getU_of_mem_eq hm37,
          getU_of_rdW_eq (fun i hi => hfr36 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.expBufAddr; omega)),
          getU_of_mem_eq (hm35.trans (hm34.trans hm33)), hy32]
    have ht_37 : getU s37 (al.expBufAddr 8) 4 = term' := by
      rw [getU_of_mem_eq hm37,
          getU_of_rdW_eq (fun i hi => hfr36 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.expBufAddr; omega)),
          getU_of_mem_eq (hm35.trans (hm34.trans hm33)), hterm32]
    have ha_37 : getU s37 (al.expBufAddr 12) 4 = acc' := by
      rw [getU_of_mem_eq hm37,
          getU_of_rdW_eq (fun i hi => hfr36 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.expBufAddr; omega)),
          getU_of_mem_eq (hm35.trans (hm34.trans hm33)), hacc32]
    obtain ⟨sf, rf, hpcf, hregsf, hx28f, hmemf, haccf⟩ := ih (by omega) term' acc' s37 hterm'_le hinv' hpc37 hregs37 hj_37 hy_37 ht_37 ha_37
    have hr_pre := (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo r11
    have hr_mid := (((((((((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo r21)
    have hr_post := (((((((r22.thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo
      (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo
      (GuardedRunsLe.of_exact r28)).thenDo r32).thenDo
      ((((r33.thenDo (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo
        (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37))
    have hmem_all : MemExcept s sf (Exp192LoopMod al) :=
      (((hmem21_exp.trans (MemExcept.of_mem_eq hm28_21 _)).trans hmem32_28).trans hmem37_32).trans hmemf
    refine ⟨sf, (((hr_pre.thenDo hr_mid).thenDo hr_post).thenDo rf).mono
      (by unfold cyExpTayIter; omega) (by unfold cyExpTayIter; omega),
      hpcf, hregsf, hx28f, hmem_all, ?_⟩
    rw [haccf]
    simp only [expTaylorLoop, show 20 - rem = j by omega]
    rfl

/-- Squaring loop (`2004..2024`): runs `rem` squarings starting from `s = 12 - rem`,
computing `expSqLoop 192 rem acc` in `expBuf[12..15]`. -/
private theorem run_exp_sq_lp {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (hk1 : 1 ≤ k) :
    ∀ (rem : Nat), rem ≤ 12 →
    ∀ (acc : Nat) (s : State),
      acc ≤ 2 ^ 192 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exp_sq_lp) →
      FPRegs al.bl.lay s →
      rdW s (al.expBufAddr 28) = BitVec.ofNat 64 (12 - rem) →
      getU s (al.expBufAddr 12) 4 = acc →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyExpSqIter + 20) (rem * cyExpSqIter + 20) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exp_sq_done) ∧
        FPRegs al.bl.lay sf ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        MemExcept s sf (Exp192LoopMod al) ∧
        getU sf (al.expBufAddr 12) 4 = expSqLoop 192 rem acc := by
  have hsb := sb_le_as18Base al
  have hlt64 := al.has18_lt
  have hhdr := al.bl.lay.hdr_ok
  have hw28 := al.expBuf_ok (off := 28) (n := 1) (by omega)
  have hw28_w : WordOk regions (al.expBufAddr 28) true := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hw28.word (i := 0) (by decide)
  have hbuf_a := al.expBuf_ok (off := 12) (n := 4) (by omega)
  have hbuf_p := al.expBuf_ok (off := 16) (n := 8) (by omega)
  have hbuf_p3 := (al.expBuf_ok (off := 19) (n := 4) (by omega)).toRead
  intro rem
  induction rem with
  | zero =>
    intro _ acc s _ hpc hregs hs hacc
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2004) (by omega) hpc dec_2004
      (pc_jal_bwd (idx := 2004) (off := 2096836) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2005) (addr := al.expBufAddr 28) (by omega) hpc1 dec_2005
      (by rw [hx28_1, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
      (idx := 2006) (rd := .x6) (rd_nat := 12) (by omega) hpc2 dec_2006 (by decide) (by decide) (by decide)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 12 := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hs]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bgeu_ex (regions := regions) (s := s3)
      (idx := 2007) (target := lbl_exp_sq_done) (by omega) hpc3 dec_2007
      (by dsimp only [execInstrBr]; rw [hx5_3, hx6_3, hpc3]; simp [lbl_exp_sq_done, signExtend13])
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r h => (hr4 r).trans ((hr3 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr2 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))) hregs1
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hrun := ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
    exact ⟨s4, hrun.mono (by omega) (by omega), hpc4, hregs4,
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)),
      MemExcept.of_mem_eq hmeq _, by rw [getU_of_mem_eq hmeq, hacc]; rfl⟩
  | succ rem ih =>
    intro hrem acc s hacc_le hpc hregs hs hacc
    set sc := 12 - (rem + 1)
    have hsc_lt : sc < 12 := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2004) (by omega) hpc dec_2004
      (pc_jal_bwd (idx := 2004) (off := 2096836) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2005) (addr := al.expBufAddr 28) (by omega) hpc1 dec_2005
      (by rw [hx28_1, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
      (idx := 2006) (rd := .x6) (rd_nat := 12) (by omega) hpc2 dec_2006 (by decide) (by decide) (by decide)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 sc := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hs]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bgeu_ex (regions := regions) (s := s3)
      (idx := 2007) (target := 2008) (by omega) hpc3 dec_2007
      (by dsimp only [execInstrBr]; rw [hx5_3, hx6_3, bv64_ult_of_lt hsc_lt (by omega), hpc3, pc_add4]; rfl)
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r h => (hr4 r).trans ((hr3 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr2 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))) hregs1
    -- 2008..2013: bi_mul_u(expBuf[16..23], expBuf[12..15], expBuf[12..15], 4, sb)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_addi_nat_ex (regions := regions) (s := s4)
      (idx := 2008) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1536) (by omega) hpc4 dec_2008 hx28_4 (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
      (idx := 2009) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1504) (by omega) hpc5 dec_2009 ((hr5 .x28 (by decide)).trans hx28_4) (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
      (idx := 2010) (rd := .x12) (rs1 := .x28) (a := al.as18Base) (off := 1504) (by omega) hpc6 dec_2010 ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)) (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx13_8, hr8⟩ := step_li_nat_ex (regions := regions) (s := s7)
      (idx := 2011) (rd := .x13) (rd_nat := 4) (by omega) hpc7 dec_2011 (by decide) (by decide) (by decide)
    have hx9_8 : s8.getReg .x9 = BitVec.ofNat 64 FP_L_W :=
      (hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hregs4.hx9)))
    obtain ⟨s9, r9, hpc9, hm9, hx14_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
      (idx := 2012) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc8 dec_2012 hx9_8 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (s := s9)
      (idx := 2013) (rd := .x1) (target := lbl_bi_mul_u) (off := (2089996 : BitVec 21)) (by omega) hpc9 dec_2013
      (pc_jal_bwd (idx := 2013) (off := 2089996) (target := 224) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm10_s : s10.mem = s.mem :=
      hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))
    have hregs10 : FPRegs al.bl.lay s10 :=
      FPRegs.of_sregs (fun r h => (hr10 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr9 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr8 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hr7 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hr6 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                (hr5 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))))) hregs4
    obtain ⟨s11, r11, hpc11, hr11, hmem11, hmul11, _, _⟩ := run_bi_mul_u
      (regions := regions) (s := s10) (dst := al.expBufAddr 16) (pa := al.expBufAddr 12)
      (pb := al.expBufAddr 12) (L := 4) (sb := al.bl.lay.sb) (ret := 2014)
      hbuf_p hbuf_a.toRead hbuf_a.toRead hhdr
      (Or.inr (by unfold AS18Layout.expBufAddr; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
      (by decide) (by omega) hpc10 hx1_10
      (by rw [(hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5))))]; congr 1)
      (by rw [(hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans hx11_6)))]; congr 1)
      (by rw [(hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans hx12_7))]; congr 1)
      ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans hx13_8))
      hregs10.hx21
    have hregs11 : FPRegs al.bl.lay s11 := FPRegs.of_sregs (fun r h => hr11 r (isCalleeSaved_of_isSReg h)) hregs10
    set acc' := (acc * acc) / 2 ^ 192
    have hacc'_le : acc' ≤ 2 ^ 192 := by
      have h1 : acc * acc ≤ 2 ^ 192 * 2 ^ 192 := Nat.mul_le_mul hacc_le hacc_le
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos 192)]; omega
    have hp3_11 : getU s11 (al.expBufAddr 19) 4 = acc' := by
      have heq := getU_8_hi4 s11 (al.expBufAddr 16)
      have haddr : al.expBufAddr 16 + 24 = al.expBufAddr 19 := by unfold AS18Layout.expBufAddr; omega
      rw [haddr, hmul11, getU_of_mem_eq hm10_s, hacc] at heq
      have hlt256 : acc' < 2 ^ 256 := lt_of_le_of_lt hacc'_le (Nat.pow_lt_pow_right (by decide) (by decide))
      rw [Nat.mod_eq_of_lt hlt256] at heq; exact heq
    -- 2014..2018: bi_copy(expBuf[12..15], expBuf[19..22], 4)
    obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := call_as18_get_base al hk1 (idx := 2014) (by omega) hpc11 dec_2014
      (pc_jal_bwd (idx := 2014) (off := 2096796) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs11
    have hregs12 := fpRegs_of_as18_get_base hr12 hregs11
    obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
      (idx := 2015) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1504) (by omega) hpc12 dec_2015 hx28_12 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx11_14, hr14⟩ := step_addi_nat_ex (regions := regions) (s := s13)
      (idx := 2016) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1560) (by omega) hpc13 dec_2016 ((hr13 .x28 (by decide)).trans hx28_12) (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_li_nat_ex (regions := regions) (s := s14)
      (idx := 2017) (rd := .x12) (rd_nat := 4) (by omega) hpc14 dec_2017 (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
      (idx := 2018) (rd := .x1) (target := lbl_bi_copy) (off := (2089476 : BitVec 21)) (by omega) hpc15 dec_2018
      (pc_jal_bwd (idx := 2018) (off := 2089476) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm16_11 : s16.mem = s11.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12)))
    have hregs16 : FPRegs al.bl.lay s16 :=
      FPRegs.of_sregs (fun r h => (hr16 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr15 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr14 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            (hr13 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))) hregs12
    obtain ⟨s17, r17, hpc17, hr17, hmem17, hcp17, _⟩ := run_bi_copy
      (regions := regions) (s := s16) (dst := al.expBufAddr 12) (src := al.expBufAddr 19) (L := 4) (ret := 2019)
      hbuf_a hbuf_p3 (Or.inr (Or.inl (by unfold AS18Layout.expBufAddr; omega))) (by decide) (by omega) hpc16 hx1_16
      (by rw [(hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13))]; congr 1)
      (by rw [(hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans hx11_14)]; congr 1)
      ((hr16 .x12 (by decide)).trans hx12_15)
    have hregs17 : FPRegs al.bl.lay s17 := FPRegs.of_sregs (fun r h => hr17 r (isNotLeafTemp_of_isSReg h)) hregs16
    -- 2019..2023: s += 1; jump back to lbl_exp_sq_lp (2004)
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := call_as18_get_base al hk1 (idx := 2019) (by omega) hpc17 dec_2019
      (pc_jal_bwd (idx := 2019) (off := 2096776) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs17
    have hregs18 := fpRegs_of_as18_get_base hr18 hregs17
    have hsc_17 : rdW s17 (al.expBufAddr 28) = BitVec.ofNat 64 sc := by
      rw [hmem17 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.expBufAddr; omega),
          rdW_of_mem_eq hm16_11,
          hmem11 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h1 | h2)
                · unfold InRange AS18Layout.expBufAddr at h1; omega
                · unfold MulHdr InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega),
          rdW_of_mem_eq hm10_s, hs]
    obtain ⟨s19, r19, hpc19, hm19, hx5_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 2020) (addr := al.expBufAddr 28) (by omega) hpc18 dec_2020
      (by rw [hx28_18, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.toRead.1 hw28_w.toRead.2.1 hw28_w.toRead.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx5_20, hr20⟩ := step_addi_nat_ex (regions := regions) (s := s19)
      (idx := 2021) (rd := .x5) (rs1 := .x5) (a := sc) (off := 1) (by omega) hpc19 dec_2021
      (by rw [hx5_19, rdW_of_mem_eq hm18, hsc_17]) (by decide) (by decide) (by decide)
    obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20)
      (idx := 2022) (addr := al.expBufAddr 28) (by omega) hpc20 dec_2022
      (by rw [(hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans hx28_18),
              show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw28_w.1 hw28_w.2.1 hw28_w.2.2
    obtain ⟨s22, r22, hpc22, hm22, hr22⟩ := step_j_ex (regions := regions) (s := s21)
      (idx := 2023) (target := lbl_exp_sq_lp) (off := (2097076 : BitVec 21)) (by omega) hpc21 dec_2023
      (pc_jal_bwd (idx := 2023) (off := 2097076) (target := 2004) (by decide) (by decide) (by omega) (by omega))
    have hregs22 : FPRegs al.bl.lay s22 :=
      FPRegs.of_sregs (fun r h => (hr22 r).trans ((hr21 r).trans ((hr20 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr19 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))) hregs18
    have hsc_22 : rdW s22 (al.expBufAddr 28) = BitVec.ofNat 64 (12 - rem) := by
      rw [rdW_of_mem_eq hm22, hwr21, hx5_20, show sc + 1 = 12 - rem by omega]
    have hacc_22 : getU s22 (al.expBufAddr 12) 4 = acc' := by
      rw [getU_of_mem_eq hm22,
          getU_of_rdW_eq (fun i hi => hfr21 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.expBufAddr; omega)),
          getU_of_mem_eq (hm20.trans (hm19.trans hm18)), hcp17, getU_of_mem_eq hm16_11, hp3_11]
    obtain ⟨sf, rf, hpcf, hregsf, hx28f, hmemf, haccf⟩ := ih (by omega) acc' s22 hacc'_le hpc22 hregs22 hsc_22 hacc_22
    have hmem22_s : MemExcept s s22 (Exp192LoopMod al) := by
      have h1 : MemExcept s s11 (Exp192LoopMod al) :=
        (MemExcept.of_mem_eq hm10_s _).trans (hmem11.mono fun a ha => by
          rcases ha with h1 | h2
          · left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
          · right; unfold MulHdr at h2; rcases h2 with h2 | h2 <;> (unfold InRange at *; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
      have h2 : MemExcept s11 s17 (Exp192LoopMod al) :=
        (MemExcept.of_mem_eq hm16_11 _).trans
          (memOnlyIn_to_exp192LoopMod al hmem17 (by unfold AS18Layout.expBufAddr; omega) (by unfold AS18Layout.expBufAddr; omega))
      have h3 : MemExcept s17 s22 (Exp192LoopMod al) := fun a ha hnot => by
        rw [rdW_of_mem_eq hm22, hfr21 a ha (fun heq => hnot (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))),
            rdW_of_mem_eq (hm20.trans (hm19.trans hm18))]
      exact (h1.trans h2).trans h3
    have hr_pre := (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo r11
    have hr_cp := ((((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17
    have hr_inc := (((r18.thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
      (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)
    refine ⟨sf, (((hr_pre.thenDo hr_cp).thenDo hr_inc).thenDo rf).mono
      (by unfold cyExpSqIter; omega) (by unfold cyExpSqIter; omega),
      hpcf, hregsf, hx28f, hmem22_s.trans hmemf, ?_⟩
    rw [haccf]; rfl

/-- **Certified RV64IM `as18_exp192` (`1935..2035`)**:
Given 4-word unsigned Q192 input `x = getU s (al.expBufAddr 0) 4`, computes the exact
Q192 value `exp192Raw x` in `(x10, x11, x12, x13)` (little-endian 4-word integer)
while modifying ONLY `Exp192Mod al` (`expBuf[4..29]` and `sb[0..31]`). -/
theorem run_as18_exp192 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State} {x ret : Nat}
    (hk1 : 1 ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_exp192))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs al.bl.lay s)
    (hx : getU s (al.expBufAddr 0) 4 = x) :
    ∃ sf : State, GuardedRunsLe regions s sf cyExp192 cyExp192 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (Exp192Mod al) ∧
      (sf.getReg .x10).toNat + 2 ^ 64 * ((sf.getReg .x11).toNat +
        2 ^ 64 * ((sf.getReg .x12).toNat + 2 ^ 64 * (sf.getReg .x13).toNat)) = exp192Raw x := by
  have hlt64 := al.has18_lt
  have hw := fun (i : Nat) (hi : i < 30) =>
    show WordOk regions (al.expBufAddr i) true by
      have h := (al.expBuf_ok (off := 0) (n := 30) (by omega)).word hi
      simpa only [AS18Layout.expBufAddr, Nat.mul_zero, Nat.add_zero] using h
  -- 1935..1939: save ra in expBuf[29], load x[3], compare against 120
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 1935) (by omega) hpc dec_1935
    (pc_jal_bwd (idx := 1935) (off := 2097112) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  have hw29 := hw 29 (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1936) (addr := al.expBufAddr 29) (by omega) hpc1 dec_1936
    (by rw [hx28_1, show (1640 : BitVec 12) = BitVec.ofNat 12 1640 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hw29.1 hw29.2.1 hw29.2.2
  have hra_s2 : rdW s2 (al.expBufAddr 29) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  have hw3 := (hw 3 (by decide)).toRead
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1937) (addr := al.expBufAddr 3) (by omega) hpc2 dec_1937
    (by rw [hr2 .x28, hx28_1, show (1432 : BitVec 12) = BitVec.ofNat 12 1432 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hw3.1 hw3.2.1 hw3.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_li_nat_ex (regions := regions) (s := s3)
    (idx := 1938) (rd := .x6) (rd_nat := 120) (by omega) hpc3 dec_1938 (by decide) (by decide) (by decide)
  have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans hx28_1))
  have hregs4 : FPRegs al.bl.lay s4 :=
    FPRegs.of_sregs (fun r h => (hr4 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hr3 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hr2 r))) hregs1
  have hmem4_s : MemExcept s s4 (Exp192Mod al) := fun a ha hnot => by
    rw [rdW_of_mem_eq (hm4.trans hm3), hfr2 a ha (fun heq => hnot (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))),
        rdW_of_mem_eq hm1]
  have hw3_eq : rdW s2 (al.expBufAddr 3) = rdW s (al.expBufAddr 3) := by
    rw [hfr2 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq hm1]
  have hx5_4 : s4.getReg .x5 = rdW s (al.expBufAddr 3) := by
    rw [hr4 .x5 (by decide), hx5_3, hw3_eq]
  have hx_eq4 : x = (rdW s (al.expBufAddr 0)).toNat +
      2 ^ 64 * ((rdW s (al.expBufAddr 1)).toNat +
        2 ^ 64 * ((rdW s (al.expBufAddr 2)).toNat +
          2 ^ 64 * (rdW s (al.expBufAddr 3)).toNat)) := by
    rw [← hx, getU_4_eq]
    simp only [AS18Layout.expBufAddr]
  have hlow3_lt : (rdW s (al.expBufAddr 0)).toNat + 2 ^ 64 * ((rdW s (al.expBufAddr 1)).toNat +
      2 ^ 64 * (rdW s (al.expBufAddr 2)).toNat) < 2 ^ 192 := by
    have h0 := (rdW s (al.expBufAddr 0)).isLt
    have h1 := (rdW s (al.expBufAddr 1)).isLt
    have h2 := (rdW s (al.expBufAddr 2)).isLt
    have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← pow_add]
    have h192 : 2 ^ 64 * 2 ^ 128 = 2 ^ 192 := by rw [← pow_add]
    have hb2 : (rdW s (al.expBufAddr 2)).toNat + 1 ≤ 2 ^ 64 := h2
    have hb1 : (rdW s (al.expBufAddr 1)).toNat + 1 ≤ 2 ^ 64 := h1
    nlinarith
  have hx_split : x = ((rdW s (al.expBufAddr 0)).toNat + 2 ^ 64 * ((rdW s (al.expBufAddr 1)).toNat +
      2 ^ 64 * (rdW s (al.expBufAddr 2)).toNat)) + (rdW s (al.expBufAddr 3)).toNat * 2 ^ 192 := by
    have h128 : 2 ^ 64 * (2 ^ 64 * 2 ^ 64) = 2 ^ 192 := by rw [← pow_add, ← pow_add]
    rw [hx_eq4]; linarith [h128]
  by_cases hge120 : 120 ≤ (rdW s (al.expBufAddr 3)).toNat
  · -- Branch taken to lbl_exp_zero (2030..2035): return (0, 0, 0, 0)
    have hx_ge : 120 * 2 ^ 192 ≤ x := by
      have : 120 * 2 ^ 192 ≤ (rdW s (al.expBufAddr 3)).toNat * 2 ^ 192 := Nat.mul_le_mul_right _ hge120
      omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bgeu_ex (regions := regions) (s := s4)
      (idx := 1939) (target := lbl_exp_zero) (by omega) hpc4 dec_1939
      (by dsimp only [execInstrBr]; rw [hx5_4, hx6_4]
          have hge_bv : (rdW s (al.expBufAddr 3)).ult (BitVec.ofNat 64 120) = false := by
            rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 120 < 2 ^ 64)]
            exact decide_eq_false (by omega)
          rw [hge_bv, hpc4]; simp [lbl_exp_zero, signExtend13])
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_li_nat_ex (regions := regions) (s := s5) (idx := 2030) (rd := .x10) (rd_nat := 0) (by omega) hpc5 dec_2030 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_li_nat_ex (regions := regions) (s := s6) (idx := 2031) (rd := .x11) (rd_nat := 0) (by omega) hpc6 dec_2031 (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_li_nat_ex (regions := regions) (s := s7) (idx := 2032) (rd := .x12) (rd_nat := 0) (by omega) hpc7 dec_2032 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx13_9, hr9⟩ := step_li_nat_ex (regions := regions) (s := s8) (idx := 2033) (rd := .x13) (rd_nat := 0) (by omega) hpc8 dec_2033 (by decide) (by decide) (by decide)
    have hx28_9 : s9.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28).trans hx28_4))))
    have hm9_2 : s9.mem = s2.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3)))))
    obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 2034) (addr := al.expBufAddr 29) (by omega) hpc9 dec_2034
      (by rw [hx28_9, show (1640 : BitVec 12) = BitVec.ofNat 12 1640 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw29.toRead.1 hw29.toRead.2.1 hw29.toRead.2.2 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_ret_ex (regions := regions) (s := s10)
      (idx := 2035) (target := ret) (by omega) hpc10 dec_2035
      (by rw [hx1_10, rdW_of_mem_eq hm9_2, hra_s2]) hret
    have hregs11 : FPRegs al.bl.lay s11 :=
      FPRegs.of_sregs (fun r h => (hr11 r).trans ((hr10 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr9 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr8 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hr7 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hr6 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hr5 r))))))) hregs4
    have hrun := (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)
    refine ⟨s11, hrun.mono (by unfold cyExp192 cyExpTayIter cyExpSqIter; omega) (by unfold cyExp192 cyExpTayIter cyExpSqIter; omega),
      hpc11, hregs11, hmem4_s.trans (MemExcept.of_mem_eq (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5)))))) _), ?_⟩
    rw [(hr11 .x10).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)))),
        (hr11 .x11).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7))),
        (hr11 .x12).trans ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8)),
        (hr11 .x13).trans ((hr10 .x13 (by decide)).trans hx13_9)]
    unfold exp192Raw
    rw [if_pos hx_ge]
    simp
  · -- Branch not taken: x < 120 * 2^192
    have hlt120 : (rdW s (al.expBufAddr 3)).toNat < 120 := by omega
    have hx_lt : x < 120 * 2 ^ 192 := by
      have h1 : (rdW s (al.expBufAddr 3)).toNat + 1 ≤ 120 := hlt120
      have h2 : ((rdW s (al.expBufAddr 3)).toNat + 1) * 2 ^ 192 ≤ 120 * 2 ^ 192 := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul] at h2; omega
    have hy_le : x / 2 ^ 12 ≤ 2 ^ 192 := by
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos 12)]
      have : 120 * 2 ^ 192 ≤ 2 ^ 192 * 2 ^ 12 := by
        rw [Nat.mul_comm 120]; exact Nat.mul_le_mul_left _ (by decide)
      omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bgeu_ex (regions := regions) (s := s4)
      (idx := 1939) (target := 1940) (by omega) hpc4 dec_1939
      (by dsimp only [execInstrBr]; rw [hx5_4, hx6_4]
          have hlt_bv : (rdW s (al.expBufAddr 3)).ult (BitVec.ofNat 64 120) = true := by
            rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 120 < 2 ^ 64)]
            exact decide_eq_true hlt120
          rw [hlt_bv, hpc4, pc_add4]; rfl)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr5 .x28).trans hx28_4
    have hregs5 : FPRegs al.bl.lay s5 := FPRegs.of_sregs (fun r _ => hr5 r) hregs4
    have hm5_4 : s5.mem = s4.mem := hm5
    have hrd_x : ∀ i < 4, rdW s5 (al.expBufAddr i) = rdW s (al.expBufAddr i) := fun i hi => by
      rw [rdW_of_mem_eq hm5_4, hmem4_s _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h1 | h2)
            · unfold InRange AS18Layout.expBufAddr at h1; omega
            · have := sb_le_as18Base al; unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega)]
    -- 1940..1957: shift x[0..3] >> 12 into expBuf[4..7]
    set w0 := rdW s (al.expBufAddr 0)
    set w1 := rdW s (al.expBufAddr 1)
    set w2 := rdW s (al.expBufAddr 2)
    set w3 := rdW s (al.expBufAddr 3)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 1940) (addr := al.expBufAddr 0) (by omega) hpc5 dec_1940
      (by rw [hx28_5, show (1408 : BitVec 12) = BitVec.ofNat 12 1408 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 0 (by decide)).toRead.1 (hw 0 (by decide)).toRead.2.1 (hw 0 (by decide)).toRead.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6) (idx := 1941) (addr := al.expBufAddr 1) (by omega) hpc6 dec_1941
      (by rw [hr6 .x28 (by decide), hx28_5, show (1416 : BitVec 12) = BitVec.ofNat 12 1416 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 1 (by decide)).toRead.1 (hw 1 (by decide)).toRead.2.1 (hw 1 (by decide)).toRead.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_srli_bv_ex (regions := regions) (s := s7) (idx := 1942) (rd := .x5) (rs1 := .x5) (sh := (12 : BitVec 6)) (v1 := w0) (by omega) hpc7 dec_1942 (by decide) (by rw [hr7 .x5 (by decide), hx5_6, hrd_x 0 (by decide)])
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_slli_bv_ex (regions := regions) (s := s8) (idx := 1943) (rd := .x7) (rs1 := .x6) (sh := (52 : BitVec 6)) (v1 := w1) (by omega) hpc8 dec_1943 (by decide) (by rw [hr8 .x6 (by decide), hx6_7, rdW_of_mem_eq hm6, hrd_x 1 (by decide)])
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_or_bv_ex (regions := regions) (s := s9) (idx := 1944) (rd := .x5) (rs1 := .x5) (rs2 := .x7) (v1 := w0 >>> 12) (v2 := w1 <<< 52) (by omega) hpc9 dec_1944 (by decide) (by rw [hr9 .x5 (by decide), hx5_8]; rfl) (by rw [hx7_9]; rfl)
    have hx28_10 : s10.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr10 .x28 (by decide)).trans ((hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans hx28_5))))
    obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := s10) (idx := 1945) (addr := al.expBufAddr 4) (by omega) hpc10 dec_1945
      (by rw [hx28_10, show (1440 : BitVec 12) = BitVec.ofNat 12 1440 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 4 (by decide)).1 (hw 4 (by decide)).2.1 (hw 4 (by decide)).2.2
    have hm10_5 : s10.mem = s5.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6)))
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11) (idx := 1946) (addr := al.expBufAddr 2) (by omega) hpc11 dec_1946
      (by rw [hr11 .x28, hx28_10, show (1424 : BitVec 12) = BitVec.ofNat 12 1424 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 2 (by decide)).toRead.1 (hw 2 (by decide)).toRead.2.1 (hw 2 (by decide)).toRead.2.2 (by decide)
    have hx6_12 : s12.getReg .x6 = w1 := by
      rw [hr12 .x6 (by decide), hr11 .x6, hr10 .x6 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7, rdW_of_mem_eq hm6, hrd_x 1 (by decide)]
    have hx5_12_eq : s12.getReg .x5 = w2 := by
      rw [hx5_12, hfr11 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega), rdW_of_mem_eq hm10_5, hrd_x 2 (by decide)]
    obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_srli_bv_ex (regions := regions) (s := s12) (idx := 1947) (rd := .x6) (rs1 := .x6) (sh := (12 : BitVec 6)) (v1 := w1) (by omega) hpc12 dec_1947 (by decide) hx6_12
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_slli_bv_ex (regions := regions) (s := s13) (idx := 1948) (rd := .x7) (rs1 := .x5) (sh := (52 : BitVec 6)) (v1 := w2) (by omega) hpc13 dec_1948 (by decide) (by rw [hr13 .x5 (by decide), hx5_12_eq])
    obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_or_bv_ex (regions := regions) (s := s14) (idx := 1949) (rd := .x6) (rs1 := .x6) (rs2 := .x7) (v1 := w1 >>> 12) (v2 := w2 <<< 52) (by omega) hpc14 dec_1949 (by decide) (by rw [hr14 .x6 (by decide), hx6_13]; rfl) (by rw [hx7_14]; rfl)
    have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans ((hr11 .x28).trans hx28_10))))
    obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (regions := regions) (s := s15) (idx := 1950) (addr := al.expBufAddr 5) (by omega) hpc15 dec_1950
      (by rw [hx28_15, show (1448 : BitVec 12) = BitVec.ofNat 12 1448 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 5 (by decide)).1 (hw 5 (by decide)).2.1 (hw 5 (by decide)).2.2
    have hm15_11 : s15.mem = s11.mem := hm15.trans (hm14.trans (hm13.trans hm12))
    obtain ⟨s17, r17, hpc17, hm17, hx6_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16) (idx := 1951) (addr := al.expBufAddr 3) (by omega) hpc16 dec_1951
      (by rw [hr16 .x28, hx28_15, show (1432 : BitVec 12) = BitVec.ofNat 12 1432 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 3 (by decide)).toRead.1 (hw 3 (by decide)).toRead.2.1 (hw 3 (by decide)).toRead.2.2 (by decide)
    have hx5_17 : s17.getReg .x5 = w2 := by
      rw [hr17 .x5 (by decide), hr16 .x5, hr15 .x5 (by decide), hr14 .x5 (by decide), hr13 .x5 (by decide), hx5_12_eq]
    have hx6_17_eq : s17.getReg .x6 = w3 := by
      rw [hx6_17, hfr16 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
          rdW_of_mem_eq hm15_11, hfr11 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
          rdW_of_mem_eq hm10_5, hrd_x 3 (by decide)]
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_srli_bv_ex (regions := regions) (s := s17) (idx := 1952) (rd := .x5) (rs1 := .x5) (sh := (12 : BitVec 6)) (v1 := w2) (by omega) hpc17 dec_1952 (by decide) hx5_17
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_slli_bv_ex (regions := regions) (s := s18) (idx := 1953) (rd := .x7) (rs1 := .x6) (sh := (52 : BitVec 6)) (v1 := w3) (by omega) hpc18 dec_1953 (by decide) (by rw [hr18 .x6 (by decide), hx6_17_eq])
    obtain ⟨s20, r20, hpc20, hm20, hx5_20, hr20⟩ := step_or_bv_ex (regions := regions) (s := s19) (idx := 1954) (rd := .x5) (rs1 := .x5) (rs2 := .x7) (v1 := w2 >>> 12) (v2 := w3 <<< 52) (by omega) hpc19 dec_1954 (by decide) (by rw [hr19 .x5 (by decide), hx5_18]; rfl) (by rw [hx7_19]; rfl)
    have hx28_20 : s20.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans ((hr16 .x28).trans hx28_15))))
    obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20) (idx := 1955) (addr := al.expBufAddr 6) (by omega) hpc20 dec_1955
      (by rw [hx28_20, show (1456 : BitVec 12) = BitVec.ofNat 12 1456 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 6 (by decide)).1 (hw 6 (by decide)).2.1 (hw 6 (by decide)).2.2
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_srli_bv_ex (regions := regions) (s := s21) (idx := 1956) (rd := .x6) (rs1 := .x6) (sh := (12 : BitVec 6)) (v1 := w3) (by omega) hpc21 dec_1956 (by decide)
      ((hr21 .x6).trans ((hr20 .x6 (by decide)).trans ((hr19 .x6 (by decide)).trans ((hr18 .x6 (by decide)).trans hx6_17_eq))))
    have hx28_22 : s22.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr22 .x28 (by decide)).trans ((hr21 .x28).trans hx28_20)
    obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (regions := regions) (s := s22) (idx := 1957) (addr := al.expBufAddr 7) (by omega) hpc22 dec_1957
      (by rw [hx28_22, show (1464 : BitVec 12) = BitVec.ofNat 12 1464 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 7 (by decide)).1 (hw 7 (by decide)).2.1 (hw 7 (by decide)).2.2
    -- 1958..1967: init term = acc = 2^192 in expBuf[8..11], [12..15], j = 1 in expBuf[28]
    obtain ⟨s24, r24, hpc24, hwr24, hfr24, hr24⟩ := step_sd_ex (regions := regions) (s := s23) (idx := 1958) (addr := al.expBufAddr 8) (by omega) hpc23 dec_1958
      (by rw [hr23 .x28, hx28_22, show (1472 : BitVec 12) = BitVec.ofNat 12 1472 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 8 (by decide)).1 (hw 8 (by decide)).2.1 (hw 8 (by decide)).2.2
    obtain ⟨s25, r25, hpc25, hwr25, hfr25, hr25⟩ := step_sd_ex (regions := regions) (s := s24) (idx := 1959) (addr := al.expBufAddr 9) (by omega) hpc24 dec_1959
      (by rw [hr24 .x28, hr23 .x28, hx28_22, show (1480 : BitVec 12) = BitVec.ofNat 12 1480 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 9 (by decide)).1 (hw 9 (by decide)).2.1 (hw 9 (by decide)).2.2
    obtain ⟨s26, r26, hpc26, hwr26, hfr26, hr26⟩ := step_sd_ex (regions := regions) (s := s25) (idx := 1960) (addr := al.expBufAddr 10) (by omega) hpc25 dec_1960
      (by rw [hr25 .x28, hr24 .x28, hr23 .x28, hx28_22, show (1488 : BitVec 12) = BitVec.ofNat 12 1488 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 10 (by decide)).1 (hw 10 (by decide)).2.1 (hw 10 (by decide)).2.2
    obtain ⟨s27, r27, hpc27, hm27, hx5_27, hr27⟩ := step_li_nat_ex (regions := regions) (s := s26) (idx := 1961) (rd := .x5) (rd_nat := 1) (by omega) hpc26 dec_1961 (by decide) (by decide) (by decide)
    have hx28_27 : s27.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr27 .x28 (by decide)).trans ((hr26 .x28).trans ((hr25 .x28).trans ((hr24 .x28).trans ((hr23 .x28).trans hx28_22))))
    obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (regions := regions) (s := s27) (idx := 1962) (addr := al.expBufAddr 11) (by omega) hpc27 dec_1962
      (by rw [hx28_27, show (1496 : BitVec 12) = BitVec.ofNat 12 1496 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 11 (by decide)).1 (hw 11 (by decide)).2.1 (hw 11 (by decide)).2.2
    obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (regions := regions) (s := s28) (idx := 1963) (addr := al.expBufAddr 12) (by omega) hpc28 dec_1963
      (by rw [hr28 .x28, hx28_27, show (1504 : BitVec 12) = BitVec.ofNat 12 1504 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 12 (by decide)).1 (hw 12 (by decide)).2.1 (hw 12 (by decide)).2.2
    obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (regions := regions) (s := s29) (idx := 1964) (addr := al.expBufAddr 13) (by omega) hpc29 dec_1964
      (by rw [hr29 .x28, hr28 .x28, hx28_27, show (1512 : BitVec 12) = BitVec.ofNat 12 1512 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 13 (by decide)).1 (hw 13 (by decide)).2.1 (hw 13 (by decide)).2.2
    obtain ⟨s31, r31, hpc31, hwr31, hfr31, hr31⟩ := step_sd_ex (regions := regions) (s := s30) (idx := 1965) (addr := al.expBufAddr 14) (by omega) hpc30 dec_1965
      (by rw [hr30 .x28, hr29 .x28, hr28 .x28, hx28_27, show (1520 : BitVec 12) = BitVec.ofNat 12 1520 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 14 (by decide)).1 (hw 14 (by decide)).2.1 (hw 14 (by decide)).2.2
    obtain ⟨s32, r32, hpc32, hwr32, hfr32, hr32⟩ := step_sd_ex (regions := regions) (s := s31) (idx := 1966) (addr := al.expBufAddr 15) (by omega) hpc31 dec_1966
      (by rw [hr31 .x28, hr30 .x28, hr29 .x28, hr28 .x28, hx28_27, show (1528 : BitVec 12) = BitVec.ofNat 12 1528 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 15 (by decide)).1 (hw 15 (by decide)).2.1 (hw 15 (by decide)).2.2
    obtain ⟨s33, r33, hpc33, hwr33, hfr33, hr33⟩ := step_sd_ex (regions := regions) (s := s32) (idx := 1967) (addr := al.expBufAddr 28) (by omega) hpc32 dec_1967
      (by rw [hr32 .x28, hr31 .x28, hr30 .x28, hr29 .x28, hr28 .x28, hx28_27, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 28 (by decide)).1 (hw 28 (by decide)).2.1 (hw 28 (by decide)).2.2
    have hregs33 : FPRegs al.bl.lay s33 := by
      refine FPRegs.of_sregs (fun r h => ?_) hregs5
      have h5 : r ≠ .x5 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h6 : r ≠ .x6 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h7 : r ≠ .x7 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr33 r).trans ((hr32 r).trans ((hr31 r).trans ((hr30 r).trans ((hr29 r).trans ((hr28 r).trans
        ((hr27 r h5).trans ((hr26 r).trans ((hr25 r).trans ((hr24 r).trans ((hr23 r).trans ((hr22 r h6).trans
          ((hr21 r).trans ((hr20 r h5).trans ((hr19 r h7).trans ((hr18 r h5).trans ((hr17 r h6).trans
            ((hr16 r).trans ((hr15 r h6).trans ((hr14 r h7).trans ((hr13 r h6).trans ((hr12 r h5).trans
              ((hr11 r).trans ((hr10 r h5).trans ((hr9 r h7).trans ((hr8 r h5).trans ((hr7 r h6).trans (hr6 r h5)))))))))))))))))))))))))))
    have hmem33_5 : MemExcept s5 s33 (Exp192Mod al) := fun a ha hnot => by
      have hne : ∀ i, 4 ≤ i → i ≤ 28 → a ≠ al.expBufAddr i := fun i hi1 hi2 heq =>
        hnot (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))
      rw [hfr33 a ha (hne 28 (by decide) (by decide)), hfr32 a ha (hne 15 (by decide) (by decide)),
          hfr31 a ha (hne 14 (by decide) (by decide)), hfr30 a ha (hne 13 (by decide) (by decide)),
          hfr29 a ha (hne 12 (by decide) (by decide)), hfr28 a ha (hne 11 (by decide) (by decide)),
          rdW_of_mem_eq hm27, hfr26 a ha (hne 10 (by decide) (by decide)),
          hfr25 a ha (hne 9 (by decide) (by decide)), hfr24 a ha (hne 8 (by decide) (by decide)),
          hfr23 a ha (hne 7 (by decide) (by decide)), rdW_of_mem_eq hm22,
          hfr21 a ha (hne 6 (by decide) (by decide)), rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17))),
          hfr16 a ha (hne 5 (by decide) (by decide)), rdW_of_mem_eq hm15_11,
          hfr11 a ha (hne 4 (by decide) (by decide)), rdW_of_mem_eq hm10_5]
    have hmem33_s : MemExcept s s33 (Exp192Mod al) :=
      (hmem4_s.trans (MemExcept.of_mem_eq hm5_4 _)).trans hmem33_5
    have hra_s33 : rdW s33 (al.expBufAddr 29) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      have hne : ∀ i, 4 ≤ i → i ≤ 28 → al.expBufAddr 29 ≠ al.expBufAddr i := fun i hi1 hi2 => by
        unfold AS18Layout.expBufAddr; omega
      have ha29 : al.expBufAddr 29 < 2 ^ 64 := by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
      rw [hfr33 _ ha29 (hne 28 (by decide) (by decide)), hfr32 _ ha29 (hne 15 (by decide) (by decide)),
          hfr31 _ ha29 (hne 14 (by decide) (by decide)), hfr30 _ ha29 (hne 13 (by decide) (by decide)),
          hfr29 _ ha29 (hne 12 (by decide) (by decide)), hfr28 _ ha29 (hne 11 (by decide) (by decide)),
          rdW_of_mem_eq hm27, hfr26 _ ha29 (hne 10 (by decide) (by decide)),
          hfr25 _ ha29 (hne 9 (by decide) (by decide)), hfr24 _ ha29 (hne 8 (by decide) (by decide)),
          hfr23 _ ha29 (hne 7 (by decide) (by decide)), rdW_of_mem_eq hm22,
          hfr21 _ ha29 (hne 6 (by decide) (by decide)), rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17))),
          hfr16 _ ha29 (hne 5 (by decide) (by decide)), rdW_of_mem_eq hm15_11,
          hfr11 _ ha29 (hne 4 (by decide) (by decide)), rdW_of_mem_eq hm10_5,
          rdW_of_mem_eq (hm5.trans (hm4.trans hm3)), hra_s2]
    have hy_33 : getU s33 (al.expBufAddr 4) 4 = x / 2 ^ 12 := by
      have hne : ∀ i j, i ≠ j → al.expBufAddr i ≠ al.expBufAddr j := fun i j h => by unfold AS18Layout.expBufAddr; omega
      have ha : ∀ i < 30, al.expBufAddr i < 2 ^ 64 := fun i hi => by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
      have h4 : rdW s33 (al.expBufAddr 4) = ((w0 >>> 12) ||| (w1 <<< 52)) := by
        rw [hfr33 _ (ha 4 (by decide)) (hne 4 28 (by decide)), hfr32 _ (ha 4 (by decide)) (hne 4 15 (by decide)),
            hfr31 _ (ha 4 (by decide)) (hne 4 14 (by decide)), hfr30 _ (ha 4 (by decide)) (hne 4 13 (by decide)),
            hfr29 _ (ha 4 (by decide)) (hne 4 12 (by decide)), hfr28 _ (ha 4 (by decide)) (hne 4 11 (by decide)),
            rdW_of_mem_eq hm27, hfr26 _ (ha 4 (by decide)) (hne 4 10 (by decide)),
            hfr25 _ (ha 4 (by decide)) (hne 4 9 (by decide)), hfr24 _ (ha 4 (by decide)) (hne 4 8 (by decide)),
            hfr23 _ (ha 4 (by decide)) (hne 4 7 (by decide)), rdW_of_mem_eq hm22,
            hfr21 _ (ha 4 (by decide)) (hne 4 6 (by decide)), rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17))),
            hfr16 _ (ha 4 (by decide)) (hne 4 5 (by decide)), rdW_of_mem_eq hm15_11, hwr11, hx5_10]
      have h5 : rdW s33 (al.expBufAddr 5) = ((w1 >>> 12) ||| (w2 <<< 52)) := by
        rw [hfr33 _ (ha 5 (by decide)) (hne 5 28 (by decide)), hfr32 _ (ha 5 (by decide)) (hne 5 15 (by decide)),
            hfr31 _ (ha 5 (by decide)) (hne 5 14 (by decide)), hfr30 _ (ha 5 (by decide)) (hne 5 13 (by decide)),
            hfr29 _ (ha 5 (by decide)) (hne 5 12 (by decide)), hfr28 _ (ha 5 (by decide)) (hne 5 11 (by decide)),
            rdW_of_mem_eq hm27, hfr26 _ (ha 5 (by decide)) (hne 5 10 (by decide)),
            hfr25 _ (ha 5 (by decide)) (hne 5 9 (by decide)), hfr24 _ (ha 5 (by decide)) (hne 5 8 (by decide)),
            hfr23 _ (ha 5 (by decide)) (hne 5 7 (by decide)), rdW_of_mem_eq hm22,
            hfr21 _ (ha 5 (by decide)) (hne 5 6 (by decide)), rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17))),
            hwr16, hx6_15]
      have h6 : rdW s33 (al.expBufAddr 6) = ((w2 >>> 12) ||| (w3 <<< 52)) := by
        rw [hfr33 _ (ha 6 (by decide)) (hne 6 28 (by decide)), hfr32 _ (ha 6 (by decide)) (hne 6 15 (by decide)),
            hfr31 _ (ha 6 (by decide)) (hne 6 14 (by decide)), hfr30 _ (ha 6 (by decide)) (hne 6 13 (by decide)),
            hfr29 _ (ha 6 (by decide)) (hne 6 12 (by decide)), hfr28 _ (ha 6 (by decide)) (hne 6 11 (by decide)),
            rdW_of_mem_eq hm27, hfr26 _ (ha 6 (by decide)) (hne 6 10 (by decide)),
            hfr25 _ (ha 6 (by decide)) (hne 6 9 (by decide)), hfr24 _ (ha 6 (by decide)) (hne 6 8 (by decide)),
            hfr23 _ (ha 6 (by decide)) (hne 6 7 (by decide)), rdW_of_mem_eq hm22, hwr21, hx5_20]
      have h7 : rdW s33 (al.expBufAddr 7) = (w3 >>> 12) := by
        rw [hfr33 _ (ha 7 (by decide)) (hne 7 28 (by decide)), hfr32 _ (ha 7 (by decide)) (hne 7 15 (by decide)),
            hfr31 _ (ha 7 (by decide)) (hne 7 14 (by decide)), hfr30 _ (ha 7 (by decide)) (hne 7 13 (by decide)),
            hfr29 _ (ha 7 (by decide)) (hne 7 12 (by decide)), hfr28 _ (ha 7 (by decide)) (hne 7 11 (by decide)),
            rdW_of_mem_eq hm27, hfr26 _ (ha 7 (by decide)) (hne 7 10 (by decide)),
            hfr25 _ (ha 7 (by decide)) (hne 7 9 (by decide)), hfr24 _ (ha 7 (by decide)) (hne 7 8 (by decide)),
            hwr23, hx6_22]; rfl
      rw [getU_4_eq]
      have he4 : al.expBufAddr 4 + 8 = al.expBufAddr 5 := by unfold AS18Layout.expBufAddr; omega
      have he5 : al.expBufAddr 4 + 16 = al.expBufAddr 6 := by unfold AS18Layout.expBufAddr; omega
      have he6 : al.expBufAddr 4 + 24 = al.expBufAddr 7 := by unfold AS18Layout.expBufAddr; omega
      rw [he4, he5, he6, h4, h5, h6, h7, rshift12_4words w0 w1 w2 w3, ← hx_eq4]
    have ht_33 : getU s33 (al.expBufAddr 8) 4 = 2 ^ 192 := by
      have hne : ∀ i j, i ≠ j → al.expBufAddr i ≠ al.expBufAddr j := fun i j h => by unfold AS18Layout.expBufAddr; omega
      have ha : ∀ i < 30, al.expBufAddr i < 2 ^ 64 := fun i hi => by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
      rw [getU_4_eq]
      have he1 : al.expBufAddr 8 + 8 = al.expBufAddr 9 := by unfold AS18Layout.expBufAddr; omega
      have he2 : al.expBufAddr 8 + 16 = al.expBufAddr 10 := by unfold AS18Layout.expBufAddr; omega
      have he3 : al.expBufAddr 8 + 24 = al.expBufAddr 11 := by unfold AS18Layout.expBufAddr; omega
      rw [he1, he2, he3,
          hfr33 _ (ha 8 (by decide)) (hne 8 28 (by decide)), hfr32 _ (ha 8 (by decide)) (hne 8 15 (by decide)),
          hfr31 _ (ha 8 (by decide)) (hne 8 14 (by decide)), hfr30 _ (ha 8 (by decide)) (hne 8 13 (by decide)),
          hfr29 _ (ha 8 (by decide)) (hne 8 12 (by decide)), hfr28 _ (ha 8 (by decide)) (hne 8 11 (by decide)),
          rdW_of_mem_eq hm27, hfr26 _ (ha 8 (by decide)) (hne 8 10 (by decide)),
          hfr25 _ (ha 8 (by decide)) (hne 8 9 (by decide)), hwr24, (show s23.getReg .x0 = 0#64 from rfl),
          hfr33 _ (ha 9 (by decide)) (hne 9 28 (by decide)), hfr32 _ (ha 9 (by decide)) (hne 9 15 (by decide)),
          hfr31 _ (ha 9 (by decide)) (hne 9 14 (by decide)), hfr30 _ (ha 9 (by decide)) (hne 9 13 (by decide)),
          hfr29 _ (ha 9 (by decide)) (hne 9 12 (by decide)), hfr28 _ (ha 9 (by decide)) (hne 9 11 (by decide)),
          rdW_of_mem_eq hm27, hfr26 _ (ha 9 (by decide)) (hne 9 10 (by decide)), hwr25, (show s24.getReg .x0 = 0#64 from rfl),
          hfr33 _ (ha 10 (by decide)) (hne 10 28 (by decide)), hfr32 _ (ha 10 (by decide)) (hne 10 15 (by decide)),
          hfr31 _ (ha 10 (by decide)) (hne 10 14 (by decide)), hfr30 _ (ha 10 (by decide)) (hne 10 13 (by decide)),
          hfr29 _ (ha 10 (by decide)) (hne 10 12 (by decide)), hfr28 _ (ha 10 (by decide)) (hne 10 11 (by decide)),
          rdW_of_mem_eq hm27, hwr26, (show s25.getReg .x0 = 0#64 from rfl),
          hfr33 _ (ha 11 (by decide)) (hne 11 28 (by decide)), hfr32 _ (ha 11 (by decide)) (hne 11 15 (by decide)),
          hfr31 _ (ha 11 (by decide)) (hne 11 14 (by decide)), hfr30 _ (ha 11 (by decide)) (hne 11 13 (by decide)),
          hfr29 _ (ha 11 (by decide)) (hne 11 12 (by decide)), hwr28, hx5_27]
      simp [← pow_add]
    have ha_33 : getU s33 (al.expBufAddr 12) 4 = 2 ^ 192 := by
      have hne : ∀ i j, i ≠ j → al.expBufAddr i ≠ al.expBufAddr j := fun i j h => by unfold AS18Layout.expBufAddr; omega
      have ha : ∀ i < 30, al.expBufAddr i < 2 ^ 64 := fun i hi => by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
      rw [getU_4_eq]
      have he1 : al.expBufAddr 12 + 8 = al.expBufAddr 13 := by unfold AS18Layout.expBufAddr; omega
      have he2 : al.expBufAddr 12 + 16 = al.expBufAddr 14 := by unfold AS18Layout.expBufAddr; omega
      have he3 : al.expBufAddr 12 + 24 = al.expBufAddr 15 := by unfold AS18Layout.expBufAddr; omega
      rw [he1, he2, he3,
          hfr33 _ (ha 12 (by decide)) (hne 12 28 (by decide)), hfr32 _ (ha 12 (by decide)) (hne 12 15 (by decide)),
          hfr31 _ (ha 12 (by decide)) (hne 12 14 (by decide)), hfr30 _ (ha 12 (by decide)) (hne 12 13 (by decide)),
          hwr29, (show s28.getReg .x0 = 0#64 from rfl),
          hfr33 _ (ha 13 (by decide)) (hne 13 28 (by decide)), hfr32 _ (ha 13 (by decide)) (hne 13 15 (by decide)),
          hfr31 _ (ha 13 (by decide)) (hne 13 14 (by decide)), hwr30, (show s29.getReg .x0 = 0#64 from rfl),
          hfr33 _ (ha 14 (by decide)) (hne 14 28 (by decide)), hfr32 _ (ha 14 (by decide)) (hne 14 15 (by decide)),
          hwr31, (show s30.getReg .x0 = 0#64 from rfl),
          hfr33 _ (ha 15 (by decide)) (hne 15 28 (by decide)), hwr32,
          (hr31 .x5).trans ((hr30 .x5).trans ((hr29 .x5).trans ((hr28 .x5).trans hx5_27)))]
      simp [← pow_add]
    have hj_33 : rdW s33 (al.expBufAddr 28) = BitVec.ofNat 64 1 := by
      rw [hwr33, (hr32 .x5).trans ((hr31 .x5).trans ((hr30 .x5).trans ((hr29 .x5).trans ((hr28 .x5).trans hx5_27))))]
    -- 1968..2003: Taylor loop (20 iterations)
    obtain ⟨s34, r34, hpc34, hregs34, hx28_34, hmem34, hacc34⟩ := run_exp_tay_lp al hk1 (x / 2 ^ 12) hy_le
      20 (le_refl 20) (2 ^ 192) (2 ^ 192) s33 (le_refl _) (by simp) hpc33 hregs33 hj_33 hy_33 ht_33 ha_33
    -- 2003: SD x28, x0, 1632 (s = 0)
    obtain ⟨s35, r35, hpc35, hwr35, hfr35, hr35⟩ := step_sd_ex (regions := regions) (s := s34)
      (idx := 2003) (addr := al.expBufAddr 28) (by omega) hpc34 dec_2003
      (by rw [hx28_34, show (1632 : BitVec 12) = BitVec.ofNat 12 1632 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 28 (by decide)).1 (hw 28 (by decide)).2.1 (hw 28 (by decide)).2.2
    have hregs35 : FPRegs al.bl.lay s35 := FPRegs.of_sregs (fun r _ => hr35 r) hregs34
    have hacc35 : getU s35 (al.expBufAddr 12) 4 = expTaylorLoop 192 (x / 2 ^ 12) 20 (2 ^ 192) (2 ^ 192) := by
      rw [getU_of_rdW_eq (fun i hi => hfr35 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by unfold AS18Layout.expBufAddr; omega)), hacc34]
    have hs_35 : rdW s35 (al.expBufAddr 28) = BitVec.ofNat 64 0 := by rw [hwr35, (show s34.getReg .x0 = 0#64 from rfl)]
    -- 2004..2024: Squaring loop (12 iterations)
    obtain ⟨s36, r36, hpc36, hregs36, hx28_36, hmem36, hacc36⟩ := run_exp_sq_lp al hk1
      12 (le_refl 12) (expTaylorLoop 192 (x / 2 ^ 12) 20 (2 ^ 192) (2 ^ 192)) s35
      (expTaylorLoop_le hy_le) hpc35 hregs35 hs_35 hacc35
    -- 2024..2029: load acc[0..3] into x10..x13, load ra from expBuf[29], return!
    obtain ⟨s37, r37, hpc37, hm37, hx10_37, hr37⟩ := step_ld_ex (regions := regions) (s := s36) (idx := 2024) (addr := al.expBufAddr 12) (by omega) hpc36 dec_2024
      (by rw [hx28_36, show (1504 : BitVec 12) = BitVec.ofNat 12 1504 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 12 (by decide)).toRead.1 (hw 12 (by decide)).toRead.2.1 (hw 12 (by decide)).toRead.2.2 (by decide)
    obtain ⟨s38, r38, hpc38, hm38, hx11_38, hr38⟩ := step_ld_ex (regions := regions) (s := s37) (idx := 2025) (addr := al.expBufAddr 13) (by omega) hpc37 dec_2025
      (by rw [hr37 .x28 (by decide), hx28_36, show (1512 : BitVec 12) = BitVec.ofNat 12 1512 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 13 (by decide)).toRead.1 (hw 13 (by decide)).toRead.2.1 (hw 13 (by decide)).toRead.2.2 (by decide)
    obtain ⟨s39, r39, hpc39, hm39, hx12_39, hr39⟩ := step_ld_ex (regions := regions) (s := s38) (idx := 2026) (addr := al.expBufAddr 14) (by omega) hpc38 dec_2026
      (by rw [hr38 .x28 (by decide), hr37 .x28 (by decide), hx28_36, show (1520 : BitVec 12) = BitVec.ofNat 12 1520 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 14 (by decide)).toRead.1 (hw 14 (by decide)).toRead.2.1 (hw 14 (by decide)).toRead.2.2 (by decide)
    obtain ⟨s40, r40, hpc40, hm40, hx13_40, hr40⟩ := step_ld_ex (regions := regions) (s := s39) (idx := 2027) (addr := al.expBufAddr 15) (by omega) hpc39 dec_2027
      (by rw [hr39 .x28 (by decide), hr38 .x28 (by decide), hr37 .x28 (by decide), hx28_36, show (1528 : BitVec 12) = BitVec.ofNat 12 1528 from rfl, bv64_add_sext12_nat (by decide)]; rfl) (hw 15 (by decide)).toRead.1 (hw 15 (by decide)).toRead.2.1 (hw 15 (by decide)).toRead.2.2 (by decide)
    obtain ⟨s41, r41, hpc41, hm41, hx1_41, hr41⟩ := step_ld_ex (regions := regions) (s := s40) (idx := 2028) (addr := al.expBufAddr 29) (by omega) hpc40 dec_2028
      (by rw [hr40 .x28 (by decide), hr39 .x28 (by decide), hr38 .x28 (by decide), hr37 .x28 (by decide), hx28_36, show (1640 : BitVec 12) = BitVec.ofNat 12 1640 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hw29.toRead.1 hw29.toRead.2.1 hw29.toRead.2.2 (by decide)
    have hmem36_33_lp : MemExcept s33 s36 (Exp192LoopMod al) := by
      have h35 : MemExcept s34 s35 (Exp192LoopMod al) := fun a ha hnot =>
        hfr35 a ha (fun heq => hnot (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)))
      exact (hmem34.trans h35).trans hmem36
    have hmem36_33 : MemExcept s33 s36 (Exp192Mod al) := hmem36_33_lp.mono (fun _ h => exp192LoopMod_subset al h)
    have hra_s36 : rdW s36 (al.expBufAddr 29) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hmem36_33_lp _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h1 | h2)
            · unfold InRange AS18Layout.expBufAddr at h1; omega
            · have := sb_le_as18Base al; unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at h2; omega),
        hra_s33]
    obtain ⟨s42, r42, hpc42, hm42, hr42⟩ := step_ret_ex (regions := regions) (s := s41)
      (idx := 2029) (target := ret) (by omega) hpc41 dec_2029
      (by rw [hx1_41, rdW_of_mem_eq (hm40.trans (hm39.trans (hm38.trans hm37))), hra_s36]) hret
    have hregs42 : FPRegs al.bl.lay s42 :=
      FPRegs.of_sregs (fun r h => (hr42 r).trans ((hr41 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hr40 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hr39 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hr38 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              (hr37 r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))))) hregs36
    have hr_pre1 := (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)
    have hr_pre2 := ((((((((((GuardedRunsLe.of_exact r12).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
      (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)
    have hr_pre3 := ((((((((((GuardedRunsLe.of_exact r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
      (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
      (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)
    have hr_done := (((((GuardedRunsLe.of_exact r37).thenDo (GuardedRunsLe.of_exact r38)).thenDo (GuardedRunsLe.of_exact r39)).thenDo
      (GuardedRunsLe.of_exact r40)).thenDo (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)
    refine ⟨s42, (((((hr_pre1.thenDo hr_pre2).thenDo hr_pre3).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo r36).thenDo hr_done |>.mono
      (by unfold cyExp192 cyExpTayIter cyExpSqIter; omega) (by unfold cyExp192 cyExpTayIter cyExpSqIter; omega),
      hpc42, hregs42,
      (hmem33_s.trans hmem36_33).trans (MemExcept.of_mem_eq (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans hm37))))) _), ?_⟩
    rw [(hr42 .x10).trans ((hr41 .x10 (by decide)).trans ((hr40 .x10 (by decide)).trans ((hr39 .x10 (by decide)).trans ((hr38 .x10 (by decide)).trans hx10_37)))),
        (hr42 .x11).trans ((hr41 .x11 (by decide)).trans ((hr40 .x11 (by decide)).trans ((hr39 .x11 (by decide)).trans hx11_38))),
        (hr42 .x12).trans ((hr41 .x12 (by decide)).trans ((hr40 .x12 (by decide)).trans hx12_39)),
        (hr42 .x13).trans ((hr41 .x13 (by decide)).trans hx13_40),
        rdW_of_mem_eq hm37, rdW_of_mem_eq (hm38.trans hm37), rdW_of_mem_eq (hm39.trans (hm38.trans hm37))]
    have he1 : al.expBufAddr 12 + 8 = al.expBufAddr 13 := by unfold AS18Layout.expBufAddr; omega
    have he2 : al.expBufAddr 12 + 16 = al.expBufAddr 14 := by unfold AS18Layout.expBufAddr; omega
    have he3 : al.expBufAddr 12 + 24 = al.expBufAddr 15 := by unfold AS18Layout.expBufAddr; omega
    rw [← he1, ← he2, ← he3, ← getU_4_eq, hacc36]
    unfold exp192Raw
    rw [if_neg (by omega)]

end HermiteSVP.Gen
