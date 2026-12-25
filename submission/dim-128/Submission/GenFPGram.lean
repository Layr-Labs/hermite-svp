import Submission.FPHelpers

/-!
# Verified Native 1×1→2-Word `MUL`/`MULH` Leaf Gram Inner Product (`fp_gram_dot`, 792..819)

Computes `getS s' (lay.slot 15) FP_L_W = gramMat B ⟨ra, hra⟩ ⟨rb, hrb⟩` in a single tight
register-only 28-instruction leaf (`18 + 15 * k` cycles, zero stack/header writes, only touches
`lay.slot 15`). Uses `MUL`/`MULH` 128-bit signed accumulation and sign-extends word 1 to words 2..4.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Exact memory footprint modified by leaf `fp_gram_dot`: ONLY `lay.slot 15` (`5` words). -/
def FPGramMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a (lay.slot 15) (lay.slot 16)

/-- Exact cycle upper bound for native `1×1→2`-word leaf `fp_gram_dot` (`23 + 15 * k`). -/
def cyFPGram (k : Nat) : Nat := 23 + 15 * k

private theorem getS_one_eq_toInt (s : State) (ptr : Nat) :
    getS s ptr 1 = (rdW s ptr).toInt := by
  unfold getS getU
  simp only [Finset.sum_range_one, mul_zero, add_zero, pow_zero, mul_one,
    show 64 * 1 - 1 = 63 by decide, show 64 * 1 = 64 by decide]
  rw [bv64_toInt_eq]

private theorem mul_mulh_mod128 (a b : BitVec 64) :
    ((((a * b).toNat : Int) + (2 ^ 64 : Int) * ((rv64_mulh a b).toNat : Int)) - a.toInt * b.toInt) %
      (2 ^ 128 : Int) = 0 := by
  let a128 : BitVec 128 := a.signExtend 128
  let b128 : BitVec 128 := b.signExtend 128
  let p : BitVec 128 := a128 * b128
  have ha128 : a128.toInt = a.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hb128 : b128.toInt = b.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hsext_toNat : ∀ (x : BitVec 64),
      ((x.signExtend 128).toNat : Int) = x.toInt ∨
      ((x.signExtend 128).toNat : Int) = x.toInt + (2 ^ 128 : Int) := by
    intro x
    have h1 := BitVec.toInt_signExtend_of_le (x := x) (v := 128) (by decide)
    have h2 := BitVec.toInt_eq_toNat_cond (x.signExtend 128)
    rw [h1] at h2
    split_ifs at h2 <;> [left; right] <;> omega
  have ha_mod_nat : a128.toNat % 2 ^ 64 = a.toNat := by
    have h1 := hsext_toNat a
    have h2 := BitVec.toInt_eq_toNat_cond a
    have hlt := a.isLt
    have hlt128 := a128.isLt
    dsimp only [a128] at hlt128 ⊢
    rcases h1 with h1 | h1 <;> split_ifs at h2 <;> omega
  have hb_mod_nat : b128.toNat % 2 ^ 64 = b.toNat := by
    have h1 := hsext_toNat b
    have h2 := BitVec.toInt_eq_toNat_cond b
    have hlt := b.isLt
    have hlt128 := b128.isLt
    dsimp only [b128] at hlt128 ⊢
    rcases h1 with h1 | h1 <;> split_ifs at h2 <;> omega
  have hlo : (a * b).toNat = p.toNat % 2 ^ 64 := by
    dsimp only [p]
    rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128),
      Nat.mul_mod a128.toNat b128.toNat, ha_mod_nat, hb_mod_nat]
  have hhi : (rv64_mulh a b).toNat = p.toNat / 2 ^ 64 := by
    dsimp only [rv64_mulh, p, a128, b128]
    rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
  have hsum : (a * b).toNat + 2 ^ 64 * (rv64_mulh a b).toNat = p.toNat := by
    rw [hlo, hhi]; exact Nat.mod_add_div p.toNat (2 ^ 64)
  have hsumI : ((a * b).toNat : Int) + (2 ^ 64 : Int) * ((rv64_mulh a b).toNat : Int) = (p.toNat : Int) := by
    exact_mod_cast hsum
  have ha_mod : ((a128.toNat : Int) - a.toInt) % (2 ^ 128 : Int) = 0 := by
    rcases hsext_toNat a with h | h <;> (dsimp only [a128]; rw [h]; omega)
  have hb_mod : ((b128.toNat : Int) - b.toInt) % (2 ^ 128 : Int) = 0 := by
    rcases hsext_toNat b with h | h <;> (dsimp only [b128]; rw [h]; omega)
  have hp_mod : ((p.toNat : Int) - (a128.toNat : Int) * (b128.toNat : Int)) % (2 ^ 128 : Int) = 0 := by
    have hpn : p.toNat = (a128.toNat * b128.toNat) % 2 ^ 128 := by simp [p, BitVec.toNat_mul]
    rw [hpn]
    have hc : (((a128.toNat * b128.toNat) % 2 ^ 128 : Nat) : Int) =
        ((a128.toNat : Int) * (b128.toNat : Int)) % (2 ^ 128 : Int) := by
      rw [Int.natCast_emod]; push_cast; rfl
    rw [hc]
    have hdiv := Int.mul_ediv_add_emod ((a128.toNat : Int) * (b128.toNat : Int)) (2 ^ 128 : Int)
    rw [show ((a128.toNat : Int) * (b128.toNat : Int)) % (2 ^ 128 : Int) - (a128.toNat : Int) * (b128.toNat : Int) =
      (2 ^ 128 : Int) * -(((a128.toNat : Int) * (b128.toNat : Int)) / (2 ^ 128 : Int)) by linarith]
    exact Int.mul_emod_right _ _
  obtain ⟨qa, hqa⟩ := Int.dvd_of_emod_eq_zero ha_mod
  obtain ⟨qb, hqb⟩ := Int.dvd_of_emod_eq_zero hb_mod
  obtain ⟨qp, hqp⟩ := Int.dvd_of_emod_eq_zero hp_mod
  rw [hsumI]
  have heq : (p.toNat : Int) - a.toInt * b.toInt =
      (2 ^ 128 : Int) * (qp + qa * (b128.toNat : Int) + a.toInt * qb) := by
    have h1 : (p.toNat : Int) = (a128.toNat : Int) * (b128.toNat : Int) + (2 ^ 128 : Int) * qp := by linarith
    have h2 : (a128.toNat : Int) = a.toInt + (2 ^ 128 : Int) * qa := by linarith
    have h3 : (b128.toNat : Int) = b.toInt + (2 ^ 128 : Int) * qb := by linarith
    rw [h1, h2, h3]; ring
  rw [heq]; exact Int.mul_emod_right _ _

private theorem acc128_step_mod128 (lo hi lp hp : BitVec 64) :
    let lo' : BitVec 64 := lo + lp
    let cy : BitVec 64 := if lo'.toNat < lp.toNat then 1#64 else 0#64
    let hi' : BitVec 64 := hi + hp + cy
    (((lo'.toNat : Int) + (2 ^ 64 : Int) * (hi'.toNat : Int)) -
      (((lo.toNat : Int) + (2 ^ 64 : Int) * (hi.toNat : Int)) +
       ((lp.toNat : Int) + (2 ^ 64 : Int) * (hp.toNat : Int)))) % (2 ^ 128 : Int) = 0 := by
  intro lo' cy hi'
  have hlo_lt := lo.isLt; have hlp_lt := lp.isLt; have hhi_lt := hi.isLt; have hhp_lt := hp.isLt
  have hlo_add : lo'.toNat + (if lo'.toNat < lp.toNat then 1 else 0) * 2 ^ 64 = lo.toNat + lp.toNat := by
    dsimp only [lo']; rw [BitVec.toNat_add]
    by_cases hov : lo.toNat + lp.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hov, if_neg (by omega)]; omega
    · have hmod : (lo.toNat + lp.toNat) % 2 ^ 64 = lo.toNat + lp.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, if_pos (by omega)]; omega
  have hcy_nat : cy.toNat = if lo'.toNat < lp.toNat then 1 else 0 := by
    dsimp only [cy]; split_ifs <;> decide
  have hhi_mod : ((hi'.toNat : Int) - ((hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int))) % (2 ^ 64 : Int) = 0 := by
    have hhi_eq : hi'.toNat = (hi.toNat + hp.toNat + cy.toNat) % 2 ^ 64 := by
      dsimp only [hi']; rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]
    rw [hhi_eq]
    have hc : (((hi.toNat + hp.toNat + cy.toNat) % 2 ^ 64 : Nat) : Int) =
        ((hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int)) % (2 ^ 64 : Int) := by
      rw [Int.natCast_emod]; push_cast; rfl
    rw [hc]
    have hdiv := Int.mul_ediv_add_emod ((hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int)) (2 ^ 64 : Int)
    rw [show ((hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int)) % (2 ^ 64 : Int) -
      ((hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int)) =
      (2 ^ 64 : Int) * -(((hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int)) / (2 ^ 64 : Int)) by linarith]
    exact Int.mul_emod_right _ _
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hhi_mod
  have hloI : (lo'.toNat : Int) + (cy.toNat : Int) * (2 ^ 64 : Int) = (lo.toNat : Int) + (lp.toNat : Int) := by
    rw [hcy_nat]; exact_mod_cast hlo_add
  have heq : ((lo'.toNat : Int) + (2 ^ 64 : Int) * (hi'.toNat : Int)) -
      (((lo.toNat : Int) + (2 ^ 64 : Int) * (hi.toNat : Int)) +
       ((lp.toNat : Int) + (2 ^ 64 : Int) * (hp.toNat : Int))) =
      (2 ^ 128 : Int) * q := by
    have hhiI : (hi'.toNat : Int) = (hi.toNat : Int) + (hp.toNat : Int) + (cy.toNat : Int) + (2 ^ 64 : Int) * q := by linarith
    rw [hhiI]
    have hpow : (2 ^ 64 : Int) * (2 ^ 64 : Int) = (2 ^ 128 : Int) := by norm_num
    nlinarith
  rw [heq]; exact Int.mul_emod_right _ _

private theorem fg_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Fin k → Fin k → Int)
    {ra rb ret : Nat} (hra_lt : ra < k) (hrb_lt : rb < k)
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem c : Nat) (accLo accHi : BitVec 64) (s : State),
      c + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fg_lp) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      FPRegs lay s →
      s.getReg .x5 = BitVec.ofNat 64 c →
      s.getReg .x6 = accLo →
      s.getReg .x7 = accHi →
      s.getReg .x10 = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride + 8 * c) →
      s.getReg .x11 = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride + 8 * c) →
      (∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) →
      (((accLo.toNat : Int) + (2 ^ 64 : Int) * (accHi.toNat : Int)) -
        ∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0)) %
        (2 ^ 128 : Int) = 0 →
      ∃ (sf : State) (loF hiF : BitVec 64),
        GuardedRunsLe regions s sf (15 * rem + 1) (15 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fg_done) ∧
        sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs lay sf ∧
        sf.mem = s.mem ∧
        sf.getReg .x6 = loF ∧
        sf.getReg .x7 = hiF ∧
        (((loF.toNat : Int) + (2 ^ 64 : Int) * (hiF.toNat : Int)) -
          gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩) % (2 ^ 128 : Int) = 0 := by
  have hk_lt63 : k < 2 ^ 63 := lt_of_le_of_lt lay.hkN (by decide)
  have hLB1 : FP_L_B = 1 := by decide
  intro rem
  induction rem with
  | zero =>
    intro c accLo accHi s hck hpc hra hregs hx5 hx6 hx7 _ _ _ hinv
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 799) (target := 812) (by omega) hpc dec_799
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hregs.hx8, bv64_bge_true_of_ge (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 799) (off := 52) (target := 812) (by decide) (by omega)))
    have hgram : ∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) =
        gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
      have hce : c = k := by omega
      rw [hce]; unfold gramMat; simp only [Matrix.of_apply]
      have hconv : ∑ t : Fin k, B ⟨ra, hra_lt⟩ t * B ⟨rb, hrb_lt⟩ t =
          ∑ t : Fin k, (if ht : t.val < k then B ⟨ra, hra_lt⟩ ⟨t.val, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t.val, ht⟩ else 0) :=
        Finset.sum_congr rfl fun t _ => by simp [t.isLt]
      rw [hconv, Fin.sum_univ_eq_sum_range (fun t => if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) k]
    exact ⟨s1, accLo, accHi, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega),
      hpc1, (hr1 .x1).trans hra, FPRegs.of_sregs (fun r _ => hr1 r) hregs, hm1,
      (hr1 .x6).trans hx6, (hr1 .x7).trans hx7, by rwa [← hgram]⟩
  | succ rem ih =>
    intro c accLo accHi s hck hpc hra hregs hx5 hx6 hx7 hx10 hx11 hB_mem hinv
    have hck_lt : c < k := by omega
    have hpa_w := (lay.bAddr_ok hra_lt hck_lt).toRead.word (show 0 < FP_L_B by decide)
    have hpb_w := (lay.bAddr_ok hrb_lt hck_lt).toRead.word (show 0 < FP_L_B by decide)
    have ha_addr : lay.bAddr ra c = lay.bBase + ra * lay.bStride + 8 * c := by
      simp only [FPLayout.bAddr, hLB1]; ring
    have hb_addr : lay.bAddr rb c = lay.bBase + rb * lay.bStride + 8 * c := by
      simp only [FPLayout.bAddr, hLB1]; ring
    rw [ha_addr, mul_zero, add_zero] at hpa_w
    rw [hb_addr, mul_zero, add_zero] at hpb_w
    let wa : BitVec 64 := rdW s (lay.bBase + ra * lay.bStride + 8 * c)
    let wb : BitVec 64 := rdW s (lay.bBase + rb * lay.bStride + 8 * c)
    let lp : BitVec 64 := wa * wb
    let hp : BitVec 64 := rv64_mulh wa wb
    let lo' : BitVec 64 := accLo + lp
    let cy : BitVec 64 := if lo'.toNat < lp.toNat then 1#64 else 0#64
    let hi' : BitVec 64 := accHi + hp + cy
    -- 799: BGE x5, x8, 812 (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 799) (target := 800) (by omega) hpc dec_799
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hregs.hx8, bv64_bge_false_of_lt hck_lt hk_lt63, hpc, pc_add4]; rfl)
    -- 800: LD x12, 0(x10)
    obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 800) (addr := lay.bBase + ra * lay.bStride + 8 * c) (by omega) hpc1 dec_800
      (by rw [(hr1 .x10).trans hx10, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hpa_w.1 hpa_w.2.1 hpa_w.2.2 (by decide)
    -- 801: LD x13, 0(x11)
    obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 801) (addr := lay.bBase + rb * lay.bStride + 8 * c) (by omega) hpc2 dec_801
      (by rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hpb_w.1 hpb_w.2.1 hpb_w.2.2 (by decide)
    have hx12_3 : s3.getReg .x12 = wa := by
      rw [hr3 .x12 (by decide), hx12_2, rdW_of_mem_eq hm1]
    have hx13_3v : s3.getReg .x13 = wb := by
      rw [hx13_3, rdW_of_mem_eq (hm2.trans hm1)]
    -- 802: MUL x14, x12, x13
    obtain ⟨s4, r4, hpc4, hm4, hx14_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3)
      (idx := 802) (rd := .x14) (val := lp) (by omega) hpc3 dec_802 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx12_3, hx13_3v]) (by decide)
    -- 803: MULH x15, x12, x13
    obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4)
      (idx := 803) (rd := .x15) (val := hp) (by omega) hpc4 dec_803 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x12 (by decide)).trans hx12_3, (hr4 .x13 (by decide)).trans hx13_3v]) (by decide)
    -- 804: ADD x6, x6, x14
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5)
      (idx := 804) (rd := .x6) (val := lo') (by omega) hpc5 dec_804 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))),
              (hr5 .x14 (by decide)).trans hx14_4]) (by decide)
    -- 805: SLTU x16, x6, x14
    obtain ⟨s7, r7, hpc7, hm7, hx16_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6)
      (idx := 805) (rd := .x16) (val := cy) (by omega) hpc6 dec_805 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [hx6_6, (hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans hx14_4)]
          dsimp only [cy]; by_cases h : lo'.toNat < lp.toNat <;> simp [BitVec.ult, h]) (by decide)
    -- 806: ADD x7, x7, x15
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7)
      (idx := 806) (rd := .x7) (val := accHi + hp) (by omega) hpc7 dec_806 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))),
              (hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans hx15_5)]) (by decide)
    -- 807: ADD x7, x7, x16
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8)
      (idx := 807) (rd := .x7) (val := hi') (by omega) hpc8 dec_807 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx7_8, (hr8 .x16 (by decide)).trans hx16_7]) (by decide)
    -- 808: ADDI x10, x10, 8
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_addi_nat_ex (regions := regions) (idx := 808) (rd := .x10) (off := 8)
      (by omega) hpc9 dec_808
      ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))))))
      (by decide) (by decide) (by decide)
    -- 809: ADDI x11, x11, 8
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_addi_nat_ex (regions := regions) (idx := 809) (rd := .x11) (off := 8)
      (by omega) hpc10 dec_809
      ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11))))))))))
      (by decide) (by decide) (by decide)
    -- 810: ADDI x5, x5, 1
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 810) (rd := .x5) (off := 1)
      (by omega) hpc11 dec_810
      ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))))))))
      (by decide) (by decide) (by decide)
    -- 811: J 799
    obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (s := s12)
      (idx := 811) (target := 799) (by omega) hpc12 dec_811
      (pc_jal_bwd (idx := 811) (off := 2097104) (target := 799) (by decide) (by decide) (by omega) (by omega))
    have hm13_s : s13.mem = s.mem :=
      hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
    have hkeep : ∀ r, (r = .x1 ∨ IsSReg r) → s13.getReg r = s.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
        rcases hr with rfl | h
        · decide
        · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r).trans ((hr12 r hne.1).trans ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans
        ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.2.2.2.2.2.2.2).trans
        ((hr6 r hne.2.1).trans ((hr5 r hne.2.2.2.2.2.2.2.2.1).trans ((hr4 r hne.2.2.2.2.2.2.2.1).trans
        ((hr3 r hne.2.2.2.2.2.2.1).trans ((hr2 r hne.2.2.2.2.2.1).trans (hr1 r))))))))))))
    have hwa_eq : wa.toInt = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ := by
      have h := hB_mem ra c hra_lt hck_lt
      rw [hLB1, ha_addr, getS_one_eq_toInt] at h; exact h
    have hwb_eq : wb.toInt = B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
      have h := hB_mem rb c hrb_lt hck_lt
      rw [hLB1, hb_addr, getS_one_eq_toInt] at h; exact h
    have hinv' : (((lo'.toNat : Int) + (2 ^ 64 : Int) * (hi'.toNat : Int)) -
        ∑ t ∈ Finset.range (c + 1), (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0)) %
        (2 ^ 128 : Int) = 0 := by
      rw [Finset.sum_range_succ, dif_pos hck_lt, ← hwa_eq, ← hwb_eq]
      have h1 := acc128_step_mod128 accLo accHi lp hp
      have h2 := mul_mulh_mod128 wa wb
      obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero h1
      obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero h2
      obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero hinv
      have heq : ((lo'.toNat : Int) + (2 ^ 64 : Int) * (hi'.toNat : Int)) -
          ((∑ t ∈ Finset.range c, if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) +
            wa.toInt * wb.toInt) =
          (2 ^ 128 : Int) * (q1 + q2 + q3) := by
        dsimp only [lo', cy, hi', lp, hp] at hq1 hq2 ⊢; linarith
      rw [heq]; exact Int.mul_emod_right _ _
    have hr_body := (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12) |>.thenDo (GuardedRunsLe.of_exact r13)
    obtain ⟨sf, loF, hiF, rf, hpcf, hraf, hregsf, hmf, hloF, hhiF, hinvF⟩ :=
      ih (c + 1) lo' hi' s13 (by omega) hpc13 ((hkeep .x1 (Or.inl rfl)).trans hra)
        (FPRegs.of_sregs (fun r hr => hkeep r (Or.inr hr)) hregs)
        ((hr13 .x5).trans hx5_12)
        ((hr13 .x6).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans hx6_6)))))))
        ((hr13 .x7).trans ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans hx7_9))))
        (by rw [hr13 .x10, hr12 .x10 (by decide), hr11 .x10 (by decide), hx10_10]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hr13 .x11, hr12 .x11 (by decide), hx11_11]; exact congrArg (BitVec.ofNat 64) (by omega))
        (fun r j hr hj => by rw [getS_of_mem_eq hm13_s]; exact hB_mem r j hr hj)
        hinv'
    exact ⟨sf, loF, hiF, (hr_body.thenDo rf).mono
      (by omega) (by simp only [instructionCycles]; omega),
      hpcf, hraf, hregsf, hmf.trans hm13_s, hloF, hhiF, hinvF⟩

/-- Factored store + RET epilogue (`812..824`) for `fp_gram_dot`: writes `loF, hiF, sign_ext(hiF) × 8` to `lay.slot 15`. -/
private theorem fp_gram_epilogue {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s8 : State} {loF hiF : BitVec 64} {ret : Nat}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * 812))
    (hra8 : s8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs8 : FPRegs lay s8)
    (hlo8 : s8.getReg .x6 = loF) (hhi8 : s8.getReg .x7 = hiF) :
    ∃ sf : State, GuardedRunsLe regions s8 sf 13 13 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s8 sf (FPGramMod lay) ∧
      rdW sf (lay.slot 15 + 8 * 0) = loF ∧
      rdW sf (lay.slot 15 + 8 * 1) = hiF ∧
      (∀ t, 2 ≤ t → t < FP_L_W → rdW sf (lay.slot 15 + 8 * t) = hiF.sshiftRight 63) := by
  have hs15 := lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hw0 := hs15.word (show 0 < FP_L_W by decide)
  have hw1 := hs15.word (show 1 < FP_L_W by decide)
  have hw2 := hs15.word (show 2 < FP_L_W by decide)
  have hw3 := hs15.word (show 3 < FP_L_W by decide)
  have hw4 := hs15.word (show 4 < FP_L_W by decide)
  have hw5 := hs15.word (show 5 < FP_L_W by decide)
  have hw6 := hs15.word (show 6 < FP_L_W by decide)
  have hw7 := hs15.word (show 7 < FP_L_W by decide)
  have hw8 := hs15.word (show 8 < FP_L_W by decide)
  have hw9 := hs15.word (show 9 < FP_L_W by decide)
  have hs15_eq : lay.tb + 1200 = lay.slot 15 := by simp only [FPLayout.slot, FP_L_W]
  obtain ⟨e1, re1, he1pc, he1m, hx10_e1, he1r⟩ := step_addi_nat_ex (regions := regions) (idx := 812) (rd := .x10) (off := 1200)
    (by decide) hpc8 dec_812 hregs8.hx22 (by decide) (by decide) (by decide)
  obtain ⟨e2, re2, he2pc, he2m, hx14_e2, he2r⟩ := step_alu_ex (regions := regions) (s := e1)
    (idx := 813) (rd := .x14) (val := hiF.sshiftRight 63) (by decide) he1pc dec_813 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(he1r .x7 (by decide)).trans hhi8]; rfl) (by decide)
  have hx10_e2 : e2.getReg .x10 = BitVec.ofNat 64 (lay.slot 15) := by
    rw [he2r .x10 (by decide), hx10_e1, hs15_eq]
  obtain ⟨e3, re3, he3pc, he3wr, he3fr, he3r⟩ := step_sd_ex (regions := regions) (s := e2)
    (idx := 814) (addr := lay.slot 15) (by decide) he2pc dec_814
    (by rw [hx10_e2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
    (by simpa using hw0.1) (by simpa using hw0.2.1) (by simpa using hw0.2.2)
  obtain ⟨e4, re4, he4pc, he4wr, he4fr, he4r⟩ := step_sd_ex (regions := regions) (s := e3)
    (idx := 815) (addr := lay.slot 15 + 8) (by decide) he3pc dec_815
    (by rw [(he3r .x10).trans hx10_e2, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw1.1) (by simpa using hw1.2.1) (by simpa using hw1.2.2)
  obtain ⟨e5, re5, he5pc, he5wr, he5fr, he5r⟩ := step_sd_ex (regions := regions) (s := e4)
    (idx := 816) (addr := lay.slot 15 + 16) (by decide) he4pc dec_816
    (by rw [(he4r .x10).trans ((he3r .x10).trans hx10_e2), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw2.1) (by simpa using hw2.2.1) (by simpa using hw2.2.2)
  obtain ⟨e6, re6, he6pc, he6wr, he6fr, he6r⟩ := step_sd_ex (regions := regions) (s := e5)
    (idx := 817) (addr := lay.slot 15 + 24) (by decide) he5pc dec_817
    (by rw [(he5r .x10).trans ((he4r .x10).trans ((he3r .x10).trans hx10_e2)), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw3.1) (by simpa using hw3.2.1) (by simpa using hw3.2.2)
  obtain ⟨e7, re7, he7pc, he7wr, he7fr, he7r⟩ := step_sd_ex (regions := regions) (s := e6)
    (idx := 818) (addr := lay.slot 15 + 32) (by decide) he6pc dec_818
    (by rw [(he6r .x10).trans ((he5r .x10).trans ((he4r .x10).trans ((he3r .x10).trans hx10_e2))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw4.1) (by simpa using hw4.2.1) (by simpa using hw4.2.2)
  have hx10_e7 : e7.getReg .x10 = BitVec.ofNat 64 (lay.slot 15) :=
    (he7r .x10).trans ((he6r .x10).trans ((he5r .x10).trans ((he4r .x10).trans ((he3r .x10).trans hx10_e2))))
  have hx14_e7 : e7.getReg .x14 = hiF.sshiftRight 63 :=
    (he7r .x14).trans ((he6r .x14).trans ((he5r .x14).trans ((he4r .x14).trans ((he3r .x14).trans hx14_e2))))
  obtain ⟨e8, re8, he8pc, he8wr, he8fr, he8r⟩ := step_sd_ex (regions := regions) (s := e7)
    (idx := 819) (addr := lay.slot 15 + 40) (by decide) he7pc dec_819
    (by rw [hx10_e7, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw5.1) (by simpa using hw5.2.1) (by simpa using hw5.2.2)
  obtain ⟨e9, re9, he9pc, he9wr, he9fr, he9r⟩ := step_sd_ex (regions := regions) (s := e8)
    (idx := 820) (addr := lay.slot 15 + 48) (by decide) he8pc dec_820
    (by rw [(he8r .x10).trans hx10_e7, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw6.1) (by simpa using hw6.2.1) (by simpa using hw6.2.2)
  obtain ⟨e10, re10, he10pc, he10wr, he10fr, he10r⟩ := step_sd_ex (regions := regions) (s := e9)
    (idx := 821) (addr := lay.slot 15 + 56) (by decide) he9pc dec_821
    (by rw [(he9r .x10).trans ((he8r .x10).trans hx10_e7), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw7.1) (by simpa using hw7.2.1) (by simpa using hw7.2.2)
  obtain ⟨e11, re11, he11pc, he11wr, he11fr, he11r⟩ := step_sd_ex (regions := regions) (s := e10)
    (idx := 822) (addr := lay.slot 15 + 64) (by decide) he10pc dec_822
    (by rw [(he10r .x10).trans ((he9r .x10).trans ((he8r .x10).trans hx10_e7)), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw8.1) (by simpa using hw8.2.1) (by simpa using hw8.2.2)
  obtain ⟨e12, re12, he12pc, he12wr, he12fr, he12r⟩ := step_sd_ex (regions := regions) (s := e11)
    (idx := 823) (addr := lay.slot 15 + 72) (by decide) he11pc dec_823
    (by rw [(he11r .x10).trans ((he10r .x10).trans ((he9r .x10).trans ((he8r .x10).trans hx10_e7))), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hw9.1) (by simpa using hw9.2.1) (by simpa using hw9.2.2)
  have hkeep_e : ∀ r, (r = .x1 ∨ IsSReg r) → e12.getReg r = s8.getReg r := fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x14 := by
      rcases hr with rfl | h
      · decide
      · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (he12r r).trans ((he11r r).trans ((he10r r).trans ((he9r r).trans ((he8r r).trans
      ((he7r r).trans ((he6r r).trans ((he5r r).trans ((he4r r).trans ((he3r r).trans ((he2r r hne.2).trans (he1r r hne.1)))))))))))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := e12)
    (idx := 824) (target := ret) (by decide) he12pc dec_824 ((hkeep_e .x1 (Or.inl rfl)).trans hra8) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => (hrf r).trans (hkeep_e r (Or.inr hr))) hregs8
  have hmem_e : MemExcept s8 sf (FPGramMod lay) := by
    have hpre : e2.mem = s8.mem := he2m.trans he1m
    have hslot16 : lay.slot 16 = lay.slot 15 + 80 := by simp only [FPLayout.slot, FP_L_W]
    have h3 : MemExcept e2 e3 (FPGramMod lay) := fun a halt hnot =>
      he3fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h4 : MemExcept e3 e4 (FPGramMod lay) := fun a halt hnot =>
      he4fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h5 : MemExcept e4 e5 (FPGramMod lay) := fun a halt hnot =>
      he5fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h6 : MemExcept e5 e6 (FPGramMod lay) := fun a halt hnot =>
      he6fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h7 : MemExcept e6 e7 (FPGramMod lay) := fun a halt hnot =>
      he7fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h8 : MemExcept e7 e8 (FPGramMod lay) := fun a halt hnot =>
      he8fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h9 : MemExcept e8 e9 (FPGramMod lay) := fun a halt hnot =>
      he9fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h10 : MemExcept e9 e10 (FPGramMod lay) := fun a halt hnot =>
      he10fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h11 : MemExcept e10 e11 (FPGramMod lay) := fun a halt hnot =>
      he11fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    have h12 : MemExcept e11 e12 (FPGramMod lay) := fun a halt hnot =>
      he12fr a halt (fun h => hnot (by subst h; simp only [FPGramMod, InRange, hslot16]; omega))
    exact (((((((((((MemExcept.of_mem_eq hpre _).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans (MemExcept.of_mem_eq hmf _)
  have hs15_lt : lay.slot 15 + 72 < 2 ^ 64 := by
    have h9 := hw9.1; unfold MEMORY_BYTES at h9; omega
  have hfr_hi : ∀ a, a < lay.slot 15 + 40 → rdW e12 a = rdW e7 a := fun a ha => by
    have hlt : a < 2 ^ 64 := Nat.lt_trans ha (Nat.lt_trans (Nat.add_lt_add_left (by decide : 40 < 72) _) hs15_lt)
    exact (he12fr a hlt (Nat.ne_of_lt (Nat.lt_trans ha (Nat.add_lt_add_left (by decide : 40 < 72) _)))).trans
      ((he11fr a hlt (Nat.ne_of_lt (Nat.lt_trans ha (Nat.add_lt_add_left (by decide : 40 < 64) _)))).trans
      ((he10fr a hlt (Nat.ne_of_lt (Nat.lt_trans ha (Nat.add_lt_add_left (by decide : 40 < 56) _)))).trans
      ((he9fr a hlt (Nat.ne_of_lt (Nat.lt_trans ha (Nat.add_lt_add_left (by decide : 40 < 48) _)))).trans
       (he8fr a hlt (Nat.ne_of_lt ha)))))
  have hfr_lo : ∀ a d, a = lay.slot 15 + d → d < 40 →
      (d < 32 → rdW e7 a = rdW e6 a) ∧ (d < 24 → rdW e6 a = rdW e5 a) ∧
      (d < 16 → rdW e5 a = rdW e4 a) ∧ (d < 8 → rdW e4 a = rdW e3 a) := by
    intro a d rfl hd
    have hlt : lay.slot 15 + d < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_trans hd (by decide : 40 < 72)) _) hs15_lt
    exact ⟨fun h => he7fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _)),
           fun h => he6fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _)),
           fun h => he5fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _)),
           fun h => he4fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _))⟩
  have hfr_hi2 : ∀ a d, a = lay.slot 15 + d → d < 72 →
      (d < 72 → rdW e12 a = rdW e11 a) ∧ (d < 64 → rdW e11 a = rdW e10 a) ∧
      (d < 56 → rdW e10 a = rdW e9 a) ∧ (d < 48 → rdW e9 a = rdW e8 a) := by
    intro a d rfl hd
    have hlt : lay.slot 15 + d < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_left hd _) hs15_lt
    exact ⟨fun h => he12fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _)),
           fun h => he11fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _)),
           fun h => he10fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _)),
           fun h => he9fr _ hlt (Nat.ne_of_lt (Nat.add_lt_add_left h _))⟩
  have hsf_w0 : rdW sf (lay.slot 15 + 8 * 0) = loF := by
    have hfl := hfr_lo (lay.slot 15 + 0) 0 rfl (by decide)
    rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 0 = lay.slot 15 + 0 by rfl,
        hfr_hi _ (Nat.add_lt_add_left (by decide) _), hfl.1 (by decide), hfl.2.1 (by decide),
        hfl.2.2.1 (by decide), hfl.2.2.2 (by decide), add_zero, he3wr, he2r .x6 (by decide), he1r .x6 (by decide), hlo8]
  have hsf_w1 : rdW sf (lay.slot 15 + 8 * 1) = hiF := by
    have hfl := hfr_lo (lay.slot 15 + 8) 8 rfl (by decide)
    rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 1 = lay.slot 15 + 8 by rfl,
        hfr_hi _ (Nat.add_lt_add_left (by decide) _), hfl.1 (by decide), hfl.2.1 (by decide),
        hfl.2.2.1 (by decide), he4wr, he3r .x7, he2r .x7 (by decide), he1r .x7 (by decide), hhi8]
  have hsf_pad : ∀ t, 2 ≤ t → t < FP_L_W → rdW sf (lay.slot 15 + 8 * t) = hiF.sshiftRight 63 := by
    intro t ht1 ht2
    have hval : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by dsimp only [FP_L_W] at ht2; omega
    rcases hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hfl := hfr_lo (lay.slot 15 + 16) 16 rfl (by decide)
      rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 2 = lay.slot 15 + 16 by rfl,
          hfr_hi _ (Nat.add_lt_add_left (by decide) _), hfl.1 (by decide), hfl.2.1 (by decide), he5wr, he4r .x14, he3r .x14, hx14_e2]
    · have hfl := hfr_lo (lay.slot 15 + 24) 24 rfl (by decide)
      rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 3 = lay.slot 15 + 24 by rfl,
          hfr_hi _ (Nat.add_lt_add_left (by decide) _), hfl.1 (by decide), he6wr, he5r .x14, he4r .x14, he3r .x14, hx14_e2]
    · rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 4 = lay.slot 15 + 32 by rfl,
          hfr_hi _ (Nat.add_lt_add_left (by decide) _), he7wr, he6r .x14, he5r .x14, he4r .x14, he3r .x14, hx14_e2]
    · have hfh := hfr_hi2 (lay.slot 15 + 40) 40 rfl (by decide)
      rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 5 = lay.slot 15 + 40 by rfl,
          hfh.1 (by decide), hfh.2.1 (by decide), hfh.2.2.1 (by decide), hfh.2.2.2 (by decide), he8wr, hx14_e7]
    · have hfh := hfr_hi2 (lay.slot 15 + 48) 48 rfl (by decide)
      rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 6 = lay.slot 15 + 48 by rfl,
          hfh.1 (by decide), hfh.2.1 (by decide), hfh.2.2.1 (by decide), he9wr, he8r .x14, hx14_e7]
    · have hfh := hfr_hi2 (lay.slot 15 + 56) 56 rfl (by decide)
      rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 7 = lay.slot 15 + 56 by rfl,
          hfh.1 (by decide), hfh.2.1 (by decide), he10wr, he9r .x14, he8r .x14, hx14_e7]
    · have hfh := hfr_hi2 (lay.slot 15 + 64) 64 rfl (by decide)
      rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 8 = lay.slot 15 + 64 by rfl,
          hfh.1 (by decide), he11wr, he10r .x14, he9r .x14, he8r .x14, hx14_e7]
    · rw [rdW_of_mem_eq hmf, show lay.slot 15 + 8 * 9 = lay.slot 15 + 72 by rfl,
          he12wr, he11r .x14, he10r .x14, he9r .x14, he8r .x14, hx14_e7]
  have hr_epi := (((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo rf
  simp only [instructionCycles] at hr_epi
  exact ⟨sf, (GuardedRunsLe.of_exact hr_epi).mono (by omega) (by omega),
    hpcf, hregs_f, hmem_e, hsf_w0, hsf_w1, hsf_pad⟩

/-- Full verified native leaf `fp_gram_dot` (`792..819`):
computes `getS sf (lay.slot 15) FP_L_W = gramMat B ⟨ra, hra⟩ ⟨rb, hrb⟩` in `23 + 15 * k` cycles! -/
theorem run_fp_gram_dot {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Fin k → Fin k → Int)
    {s : State} {ra rb ret : Nat} (hra_lt : ra < k) (hrb_lt : rb < k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B) - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_gram_dot))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ra)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rb)
    (hregs : FPRegs lay s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPGram k) (cyFPGram k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPGramMod lay) ∧
      getS sf (lay.slot 15) FP_L_W = gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
  have hs15_ok : BufOk regions (lay.slot 15) FP_L_W true := lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hw0 := hs15_ok.word (show 0 < FP_L_W by decide)
  have hw1 := hs15_ok.word (show 1 < FP_L_W by decide)
  have hw2 := hs15_ok.word (show 2 < FP_L_W by decide)
  have hw3 := hs15_ok.word (show 3 < FP_L_W by decide)
  have hw4 := hs15_ok.word (show 4 < FP_L_W by decide)
  have hw5 := hs15_ok.word (show 5 < FP_L_W by decide)
  have hw6 := hs15_ok.word (show 6 < FP_L_W by decide)
  have hw7 := hs15_ok.word (show 7 < FP_L_W by decide)
  have hw8 := hs15_ok.word (show 8 < FP_L_W by decide)
  have hw9 := hs15_ok.word (show 9 < FP_L_W by decide)
  -- 792..798: ptr_a, ptr_b, c := 0, acc_lo := 0, acc_hi := 0
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_mul_nat_ex (regions := regions) (idx := 792) (rd := .x10)
    (by omega) hpc dec_792 hx10 hregs.hx27 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_add_nat_ex (regions := regions) (idx := 793) (rd := .x10)
    (by omega) hpc1 dec_793 ((hr1 .x19 (by decide)).trans hregs.hx19) hx10_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_mul_nat_ex (regions := regions) (idx := 794) (rd := .x11)
    (by omega) hpc2 dec_794 ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))
    ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hregs.hx27)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_add_nat_ex (regions := regions) (idx := 795) (rd := .x11)
    (by omega) hpc3 dec_795 ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))
    hx11_3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 796) (rd := .x5) (rd_nat := 0)
    (by omega) hpc4 dec_796 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_li_nat_ex (regions := regions) (idx := 797) (rd := .x6) (rd_nat := 0)
    (by omega) hpc5 dec_797 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 798) (rd := .x7) (rd_nat := 0)
    (by omega) hpc6 dec_798 (by decide) (by decide) (by decide)
  have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hkeep7 : ∀ r, (r = .x1 ∨ IsSReg r) → s7.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | h
      · decide
      · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 r hne.2.2.1).trans ((hr6 r hne.2.1).trans ((hr5 r hne.1).trans ((hr4 r hne.2.2.2.2).trans
      ((hr3 r hne.2.2.2.2).trans ((hr2 r hne.2.2.2.1).trans (hr1 r hne.2.2.2.1))))))
  have hregs7 : FPRegs lay s7 := FPRegs.of_sregs (fun r hr => hkeep7 r (Or.inr hr)) hregs
  -- 799..811: fg_lp_loop
  obtain ⟨s8, loF, hiF, r8, hpc8, hra8, hregs8, hm8_7, hlo8, hhi8, hinv8⟩ :=
    fg_lp_loop lay B hra_lt hrb_lt hret k 0 0#64 0#64 s7 (by omega) hpc7
      ((hkeep7 .x1 (Or.inl rfl)).trans hra) hregs7
      ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5))
      ((hr7 .x6 (by decide)).trans hx6_6) hx7_7
      (by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hx10_2]; simp)
      (by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hx11_4]; simp)
      (fun r j hr hj => by rw [getS_of_mem_eq hm7_s]; exact hB_mem r j hr hj)
      (by simp)
  -- 812..824: store loF, hiF, sign_ext(hiF) × 8 into lay.slot 15, RET
  obtain ⟨sf, hr_epi, hpcf, hregs_f, hmem_e8, hsf_w0, hsf_w1, hsf_pad⟩ :=
    fp_gram_epilogue lay hret hpc8 hra8 hregs8 hlo8 hhi8
  have hmem_e : MemExcept s sf (FPGramMod lay) :=
    (MemExcept.of_mem_eq (hm8_7.trans hm7_s) _).trans hmem_e8
  have hsext : getS sf (lay.slot 15) FP_L_W = getS sf (lay.slot 15) 2 :=
    getS_sext_eq (by decide) (by decide) (fun _ _ => rfl) (fun t ht1 ht2 => by
      rw [hsf_pad t ht1 ht2, show (2 - 1 : Nat) = 1 by decide, hsf_w1])
  have hu2 : getU sf (lay.slot 15) 2 = loF.toNat + 2 ^ 64 * hiF.toNat := by
    simp only [getU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hsf_w0, hsf_w1]; ring
  have hgram_abs : |gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩| < 2 ^ (64 * 2 - 1) := by
    have hle : |gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩| ≤ (k : Int) * Bmax ^ 2 := by
      unfold gramMat; simp only [Matrix.of_apply]
      calc |∑ c : Fin k, B ⟨ra, hra_lt⟩ c * B ⟨rb, hrb_lt⟩ c|
          ≤ ∑ c : Fin k, |B ⟨ra, hra_lt⟩ c * B ⟨rb, hrb_lt⟩ c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin k, Bmax ^ 2 := Finset.sum_le_sum fun c _ => by
            rw [abs_mul, sq]; exact mul_le_mul (hB_bnd _ _) (hB_bnd _ _) (abs_nonneg _) hBmax_nn
        _ = (k : Int) * Bmax ^ 2 := by simp
    have hfit2 : (k : Int) * Bmax ^ 2 < 2 ^ (64 * 2 - 1) := by
      simpa only [FP_L_B] using hsum_fit
    exact lt_of_le_of_lt hle hfit2
  have hgram_eq : getS sf (lay.slot 15) FP_L_W = gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
    rw [hsext]
    have hmod_s := getS_sub_getU_mod sf (lay.slot 15) 2
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hmod_s
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hinv8
    have hmod_diff : (getS sf (lay.slot 15) 2 - gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩) % (2 ^ (64 * 2) : Int) = 0 := by
      have hu2I : (getU sf (lay.slot 15) 2 : Int) = (loF.toNat : Int) + (2 ^ 64 : Int) * (hiF.toNat : Int) := by
        exact_mod_cast hu2
      rw [show (2 ^ (64 * 2) : Int) = (2 ^ 128 : Int) by decide] at hq1 ⊢
      have heq : getS sf (lay.slot 15) 2 - gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ = (2 ^ 128 : Int) * (q1 + q2) := by
        linarith
      rw [heq]; exact Int.mul_emod_right _ _
    have hb2 := getS_bounds sf (lay.slot 15) 2 (by decide)
    exact eq_of_mod_pow64 (by decide) hmod_diff hb2.1 hb2.2 (abs_lt.mp hgram_abs).1.le (abs_lt.mp hgram_abs).2
  have hr_pre := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
  exact ⟨sf, ((hr_pre.thenDo r8).thenDo hr_epi).mono
    (by unfold cyFPGram; omega)
    (by unfold cyFPGram; omega),
    hpcf, hregs_f, hmem_e, hgram_eq⟩

end HermiteSVP.Gen
