import Submission.FPHelpers

/-!
# Half-scale `MU` table helpers

The triangular `MU` table stores `MU_row / 2` in `FP_L_MU = 3` signed limbs
(exact floor division of the five-limb Cholesky coefficient). Read sites
sign-extend the stored entry into a five-limb slot and double it with
`bi_add`; the pass write site shifts the five-limb coefficient right by one
bit and stores the low three limbs.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem mu_two_fits (a : Int)
    (hlo : -(2 ^ (64 * FP_L_MU - 1) : Int) ≤ a)
    (hhi : a < (2 ^ (64 * FP_L_MU - 1) : Int)) :
    -(2 ^ (64 * FP_L_W - 1) : Int) ≤ a + a ∧ a + a < (2 ^ (64 * FP_L_W - 1) : Int) := by
  have hexp : 64 * FP_L_MU ≤ 64 * FP_L_W - 1 := by decide
  have hpow : (2 : Int) ^ (64 * FP_L_MU) ≤ (2 : Int) ^ (64 * FP_L_W - 1) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have h2 : (2 : Int) ^ (64 * FP_L_MU) = 2 * 2 ^ (64 * FP_L_MU - 1) := by
    conv_lhs => rw [show 64 * FP_L_MU = (64 * FP_L_MU - 1) + 1 by decide]
    rw [pow_succ]; ring
  constructor <;> nlinarith [hlo, hhi, hpow]

/-- Execute the Cholesky read-side doubling tail (`408 -> 969..972 -> 416`). -/
theorem run_mu_double_chol {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s : State}
    (hW_pos : 0 < FP_L_W) (hW_lt : FP_L_W < 2 ^ 60)
    (hslot : BufOk regions (lay.slot 14) FP_L_W true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 408))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (lay.slot 14))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 FP_L_W)
    (hlo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤
      getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W)
    (hhi : getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W <
      (2 : Int) ^ (64 * FP_L_W - 1)) :
    ∃ sf : State, GuardedRunsLe regions s sf (9 + 15 * FP_L_W) (9 + 15 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 416) ∧
      (∀ r, IsNotLeafTemp r → r ≠ .x1 → r ≠ .x11 → r ≠ .x12 →
        sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (lay.slot 14) (lay.slot 14 + 8 * FP_L_W) ∧
      getS sf (lay.slot 14) FP_L_W =
        getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W := by
  -- 408: J 969
  obtain ⟨a1, ra1, hpc1, hm1, hr1⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 408) (target := 969) (by omega) hpc dec_408
    (pc_jal_fwd (idx := 408) (off := 2244) (target := 969) (by decide) (by decide))
  -- 969: ADDI x11, x10, 0
  obtain ⟨a2, ra2, hpc2, hm2, hx11_2, hr2⟩ := step_addi_nat_ex (regions := regions) (s := a1)
    (idx := 969) (rd := .x11) (off := 0) (by omega) hpc1 dec_969
    ((hr1 .x10 (by decide)).trans hx10) (by decide) (by decide) (by decide)
  -- 970: ADDI x12, x10, 0
  obtain ⟨a3, ra3, hpc3, hm3, hx12_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := a2)
    (idx := 970) (rd := .x12) (off := 0) (by omega) hpc2 dec_970
    ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
    (by decide) (by decide) (by decide)
  -- 971: JAL x1, 29
  obtain ⟨a4, ra4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := a3)
    (idx := 971) (target := 29) (rd := .x1) (by omega) hpc3 dec_971
    (pc_jal_bwd (idx := 971) (off := 2093384) (target := 29) (by decide) (by decide) (by omega) (by decide))
    (by decide)
  have hm4_s : a4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx10_4 : a4.getReg .x10 = BitVec.ofNat 64 (lay.slot 14) :=
    (hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
      ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))
  have hx13_4 : a4.getReg .x13 = BitVec.ofNat 64 FP_L_W :=
    (hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans
      ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)))
  have hx11_2' : a2.getReg .x11 = BitVec.ofNat 64 (lay.slot 14) := by
    rw [hx11_2, (hr1 .x10 (by decide)).trans hx10]
  obtain ⟨a5, ra5, hpc5, hreg5, hmem5, hadd5⟩ := run_bi_add (regions := regions) (s := a4)
    (dst := lay.slot 14) (pa := lay.slot 14) (pb := lay.slot 14) (L := FP_L_W) (ret := 972)
    hslot hslot.toRead hslot.toRead (Or.inl rfl) (Or.inl rfl) hW_lt (by omega)
    hpc4 hx1_4 hx10_4
    ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans
      ((hr2 .x11 (by decide)).trans hx11_2')))
    ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_3)) hx13_4
  have h5_s : a5.mem = s.mem := hmem5.trans hm4_s
  -- 972: J 416
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := a5)
    (idx := 972) (target := 416) (by omega) hpc5 dec_972
    (pc_jal_bwd (idx := 972) (off := 2094928) (target := 416) (by decide) (by decide) (by omega) (by decide))
  have hreg : ∀ r, IsNotLeafTemp r → r ≠ .x1 → r ≠ .x11 → r ≠ .x12 →
      sf.getReg r = s.getReg r := by
    intro r hr h1 h11 h12
    exact (hrf r).trans ((hreg5 r hr).trans ((hr4 r (by tauto)).trans ((hr3 r (by tauto)).trans
      ((hr2 r (by tauto)).trans ((hr1 r (by tauto)))))))
  have hval : getS sf (lay.slot 14) FP_L_W =
      getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W := by
    have h0 : getS sf (lay.slot 14) FP_L_W = getS a5 (lay.slot 14) FP_L_W := by
      rw [getS_of_mem_eq hmf _ _]
    rw [h0, getS_add_of_bi_add hW_pos hadd5 (by
          rw [show getS a4 (lay.slot 14) FP_L_W = getS s (lay.slot 14) FP_L_W from
            getS_of_mem_eq hm4_s _ _]; exact hlo) (by
          rw [show getS a4 (lay.slot 14) FP_L_W = getS s (lay.slot 14) FP_L_W from
            getS_of_mem_eq hm4_s _ _]; exact hhi)]
    rw [show getS a4 (lay.slot 14) FP_L_W = getS s (lay.slot 14) FP_L_W from
      getS_of_mem_eq hm4_s _ _]
  have hmem_all : MemOnlyIn s sf (lay.slot 14) (lay.slot 14 + 8 * FP_L_W) :=
    ((MemOnlyIn.of_mem_eq hm4_s _ _).trans (hmem5.mono le_rfl le_rfl)).trans
      (MemOnlyIn.of_mem_eq hmf _ _)
  have hr_a := (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo
    (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)
  have hr_b := (GuardedRunsLe.of_exact hr_a).thenDo ra5
  have hr_c := (hr_b.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega)
  exact ⟨sf, hr_c, hpcf, hreg, hmem_all, hval⟩

/-- Execute the size-reduction read-side doubling tail (`614 -> 973..977 -> 615`). -/
theorem run_mu_double_sr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s : State}
    (hW_pos : 0 < FP_L_W) (hW_lt : FP_L_W < 2 ^ 60)
    (hslot : BufOk regions (lay.slot 14) FP_L_W true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 614))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (lay.slot 14))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 FP_L_W)
    (hlo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤
      getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W)
    (hhi : getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W <
      (2 : Int) ^ (64 * FP_L_W - 1)) :
    ∃ sf : State, GuardedRunsLe regions s sf (9 + 15 * FP_L_W) (9 + 15 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 615) ∧
      sf.getReg .x10 = BitVec.ofNat 64 16 ∧
      (∀ r, IsNotLeafTemp r → r ≠ .x1 → r ≠ .x11 → r ≠ .x12 →
        sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (lay.slot 14) (lay.slot 14 + 8 * FP_L_W) ∧
      getS sf (lay.slot 14) FP_L_W =
        getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W := by
  -- 614: J 973
  obtain ⟨a1, ra1, hpc1, hm1, hr1⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 614) (target := 973) (by omega) hpc dec_614
    (pc_jal_fwd (idx := 614) (off := 1436) (target := 973) (by decide) (by decide))
  obtain ⟨a2, ra2, hpc2, hm2, hx11_2, hr2⟩ := step_addi_nat_ex (regions := regions) (s := a1)
    (idx := 973) (rd := .x11) (off := 0) (by omega) hpc1 dec_973
    ((hr1 .x10 (by decide)).trans hx10) (by decide) (by decide) (by decide)
  obtain ⟨a3, ra3, hpc3, hm3, hx12_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := a2)
    (idx := 974) (rd := .x12) (off := 0) (by omega) hpc2 dec_974
    ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)) (by decide) (by decide) (by decide)
  obtain ⟨a4, ra4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := a3)
    (idx := 975) (target := 29) (rd := .x1) (by omega) hpc3 dec_975
    (pc_jal_bwd (idx := 975) (off := 2093368) (target := 29) (by decide) (by decide) (by omega) (by decide))
    (by decide)
  have hm4_s : a4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx10_4 : a4.getReg .x10 = BitVec.ofNat 64 (lay.slot 14) :=
    (hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
      ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))
  have hx13_4 : a4.getReg .x13 = BitVec.ofNat 64 FP_L_W :=
    (hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans
      ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)))
  have hx11_2' : a2.getReg .x11 = BitVec.ofNat 64 (lay.slot 14) := by
    rw [hx11_2, (hr1 .x10 (by decide)).trans hx10]
  obtain ⟨a5, ra5, hpc5, hreg5, hmem5, hadd5⟩ := run_bi_add (regions := regions) (s := a4)
    (dst := lay.slot 14) (pa := lay.slot 14) (pb := lay.slot 14) (L := FP_L_W) (ret := 976)
    hslot hslot.toRead hslot.toRead (Or.inl rfl) (Or.inl rfl) hW_lt (by omega)
    hpc4 hx1_4 hx10_4
    ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans
      ((hr2 .x11 (by decide)).trans hx11_2')))
    ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_3)) hx13_4
  have h5_s : a5.mem = s.mem := hmem5.trans hm4_s
  -- 976: ADDI x10, x0, 16
  obtain ⟨a6, ra6, hpc6, hm6, hx10_6, hr6⟩ := step_li_nat_ex (regions := regions) (s := a5)
    (idx := 976) (rd := .x10) (rd_nat := 16) (by omega) hpc5 dec_976
    (by decide) (by decide) (by decide)
  -- 977: J 615
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := a6)
    (idx := 977) (target := 615) (by omega) hpc6 dec_977
    (pc_jal_bwd (idx := 977) (off := 2095704) (target := 615) (by decide) (by decide) (by omega) (by decide))
  have hreg : ∀ r, IsNotLeafTemp r → r ≠ .x1 → r ≠ .x11 → r ≠ .x12 →
      sf.getReg r = s.getReg r := by
    intro r hr h1 h11 h12
    exact (hrf r).trans ((hr6 r (by tauto)).trans ((hreg5 r hr).trans
      ((hr4 r (by tauto)).trans ((hr3 r (by tauto)).trans
        ((hr2 r (by tauto)).trans ((hr1 r (by tauto))))))))
  have hx10_f : sf.getReg .x10 = BitVec.ofNat 64 16 := by
    rw [hrf .x10, hx10_6]
  have hval : getS sf (lay.slot 14) FP_L_W =
      getS s (lay.slot 14) FP_L_W + getS s (lay.slot 14) FP_L_W := by
    have h0 : getS sf (lay.slot 14) FP_L_W = getS a5 (lay.slot 14) FP_L_W := by
      rw [getS_of_mem_eq (hmf.trans (hm6.trans h5_s)) _ _]
      rfl
    have hmem6 : a6.mem = a5.mem := hm6
    rw [show getS sf (lay.slot 14) FP_L_W = getS a6 (lay.slot 14) FP_L_W from getS_of_mem_eq hmf _ _,
        getS_of_mem_eq hm6 _ _,
        getS_add_of_bi_add hW_pos hadd5 (by
          rw [show getS a4 (lay.slot 14) FP_L_W = getS s (lay.slot 14) FP_L_W from
            getS_of_mem_eq hm4_s _ _]; exact hlo) (by
          rw [show getS a4 (lay.slot 14) FP_L_W = getS s (lay.slot 14) FP_L_W from
            getS_of_mem_eq hm4_s _ _]; exact hhi)]
    rw [show getS a4 (lay.slot 14) FP_L_W = getS s (lay.slot 14) FP_L_W from
      getS_of_mem_eq hm4_s _ _]
  have hmem_all : MemOnlyIn s sf (lay.slot 14) (lay.slot 14 + 8 * FP_L_W) :=
    ((MemOnlyIn.of_mem_eq hm4_s _ _).trans (hmem5.mono le_rfl le_rfl)).trans
      ((MemOnlyIn.of_mem_eq hm6 _ _).trans (MemOnlyIn.of_mem_eq hmf _ _))
  have hr_a := (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo
    (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)
  have hr_b := (GuardedRunsLe.of_exact hr_a).thenDo ra5
  have hr_c := (((hr_b.thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact rf))).mono (by omega) (by omega)
  exact ⟨sf, hr_c, hpcf, hx10_f, hreg, hmem_all, hval⟩

-- =====================================================================
-- Half-scale write tail (`804 -> 978..994 -> 805`)
-- =====================================================================

private theorem nat_lor_mul_pow2_eq_add : ∀ (sh b a : Nat), a < 2 ^ sh → (b * 2 ^ sh) ||| a = b * 2 ^ sh + a
  | 0, b, a, ha => by
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | sh + 1, b, a, ha => by
      have ih := nat_lor_mul_pow2_eq_add sh b (a / 2) (by rw [Nat.pow_succ] at ha; omega)
      have hmul : b * 2 ^ (sh + 1) = 2 * (b * 2 ^ sh) := by rw [Nat.pow_succ]; ring
      have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      rw [hmul, ha_eq]
      have hstep : ∀ (x y r : Nat), r < 2 → (2 * x) ||| (2 * y + r) = 2 * (x ||| y) + r := fun x y r hr => by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have h1 : (2 * x) % 2 = 0 := by omega
          have h2 : (2 * y + r) % 2 = r := by omega
          have h3 : (2 * (x ||| y) + r) % 2 = r := by omega
          rw [h1, h2, h3]; simp
        | succ k =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
              show (2 * x) / 2 = x by omega, show (2 * y + r) / 2 = y by omega,
              show (2 * (x ||| y) + r) / 2 = x ||| y by omega, Nat.testBit_or]
      rw [hstep (b * 2 ^ sh) (a / 2) (a % 2) (by omega), ih]; ring

private theorem bv64_or_shift_add {a b sh : Nat} (hsh : sh < 64)
    (ha : a < 2 ^ sh) (hb : b * 2 ^ sh < 2 ^ 64) :
    (BitVec.ofNat 64 (b * 2 ^ sh) ||| BitVec.ofNat 64 a) = BitVec.ofNat 64 (b * 2 ^ sh + a) := by
  have hsum : b * 2 ^ sh + a < 2 ^ 64 := by
    have hpow : 2 ^ sh ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hpow
    have hbq : b < q := by nlinarith
    nlinarith
  have ha64 : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hsh)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hsum]
  exact nat_lor_mul_pow2_eq_add sh b a ha

private theorem bv64_shr1_or_slli63_toNat (lo hi : BitVec 64) :
    ((lo >>> (1 : BitVec 6).toNat) ||| (hi <<< (63 : BitVec 6).toNat)).toNat =
      lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63 := by
  have hlo : (lo >>> (1 : BitVec 6).toNat) = BitVec.ofNat 64 (lo.toNat / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide,
        Nat.shiftRight_eq_div_pow, Nat.pow_one, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := lo.isLt; omega)]
  have hhi : (hi <<< (63 : BitVec 6).toNat) = BitVec.ofNat 64 ((hi.toNat % 2) * 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat]
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    rw [h64, Nat.mul_mod_mul_right]
    have hlt : (hi.toNat % 2) * 2 ^ 63 < 2 ^ 64 := by
      have h1 : hi.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2 : (hi.toNat % 2) * 2 ^ 63 < 2 * 2 ^ 63 :=
        Nat.mul_lt_mul_of_pos_right h1 (by decide)
      rwa [show 2 * 2 ^ 63 = 2 ^ 64 by decide] at h2
    rw [Nat.mod_eq_of_lt hlt]
  rw [hlo, hhi]
  have ha : lo.toNat / 2 < 2 ^ 63 := by have := lo.isLt; omega
  have hb : (hi.toNat % 2) * 2 ^ 63 < 2 ^ 64 := by
    have h1 : hi.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : (hi.toNat % 2) * 2 ^ 63 < 2 * 2 ^ 63 :=
      Nat.mul_lt_mul_of_pos_right h1 (by decide)
    rwa [show 2 * 2 ^ 63 = 2 ^ 64 by decide] at h2
  have hsum : (hi.toNat % 2) * 2 ^ 63 + lo.toNat / 2 < 2 ^ 64 := by
    have : lo.toNat / 2 < 2 ^ 63 := by have := lo.isLt; omega
    omega
  rw [bv64_or_shift_add (sh := 63) (a := lo.toNat / 2) (b := hi.toNat % 2)
    (by decide) ha hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

/-- Pure value of the half-scale write. -/
private theorem signed_half_mod_eq (U4 : Nat) (X : Int)
    (hcong : (U4 : Int) % (2 ^ 256 : Int) = X % (2 ^ 256 : Int))
    (hU4lt : U4 < 2 ^ 256)
    (hlo : -(2 ^ 192 : Int) < X) (hhi : X < 2 ^ 192) :
    let U : Nat := (U4 / 2) % 2 ^ 192
    (if U < 2 ^ 191 then (U : Int) else (U : Int) - 2 ^ 192) = X / 2 := by
  intro U
  have hU4mod : (U4 : Int) % (2 ^ 256 : Int) = (U4 : Int) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hU4lt)
  rw [hU4mod] at hcong
  have hP256 : (2 : Int) ^ 256 = 2 ^ 255 * 2 := by decide
  have hP192 : (2 : Int) ^ 192 = 2 ^ 191 * 2 := by decide
  have hP255dvd : (2 : Int) ^ 192 ∣ (2 : Int) ^ 255 := ⟨2 ^ 63, by decide⟩
  by_cases hX0 : 0 ≤ X
  · have hXlt : X < (2 ^ 256 : Int) := by
      have : (2 : Int) ^ 192 < 2 ^ 256 := by decide
      omega
    have hXmod : X % (2 ^ 256 : Int) = X := Int.emod_eq_of_lt hX0 hXlt
    rw [hXmod] at hcong
    have hU4val : U4 = X.toNat := by
      have h1 : (U4 : Int) = (X.toNat : Int) := by omega
      exact_mod_cast h1
    have hU4div : U4 / 2 = X.toNat / 2 := by rw [hU4val]
    have hXtoNat : X / 2 = (X.toNat / 2 : Int) := by
      have hXnat : X = (X.toNat : Int) := by omega
      rw [hXnat]
      norm_num
    rw [hU4div, hXtoNat]
    have hXtoNat_lt : X.toNat / 2 < 2 ^ 191 := by
      have h := X.toNat < 2 ^ 192 := by omega
      omega
    have hmodlt : (X.toNat / 2) % 2 ^ 192 = X.toNat / 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmodlt]
    have hif : X.toNat / 2 < 2 ^ 191 := hXtoNat_lt
    rw [if_pos hif]
    exact_mod_cast rfl
  · have hXneg : X < 0 := by omega
    have hXmod : X % (2 ^ 256 : Int) = X + 2 ^ 256 := by
      have hXgt : -(2 ^ 256 : Int) ≤ X := by
        have : (2 : Int) ^ 192 < 2 ^ 256 := by decide
        omega
      have h := Int.add_emod_right X (2 ^ 256 : Int)
      have h2 : (X + 2 ^ 256) % (2 ^ 256 : Int) = X + 2 ^ 256 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hadd : (X + 2 ^ 256) % (2 ^ 256 : Int) = X % (2 ^ 256 : Int) := by
        have := Int.add_emod_right X (2 ^ 256 : Int)
        simpa using this
      omega
    rw [hXmod] at hcong
    -- U4 = X + 2^256 as integers
    have hU4val : (U4 : Int) = X + 2 ^ 256 := hcong
    -- write X = 2*(X/2) + X%2
    have hXdecomp := Int.ediv_add_emod X 2
    have hrem0 : 0 ≤ X % 2 := Int.emod_nonneg X (by decide)
    have hremlt : X % 2 < 2 := Int.emod_lt_of_pos X (by decide)
    let K : Int := X / 2 + 2 ^ 255
    have hKpos : 0 ≤ K := by
      have : -(2 : Int) ^ 191 ≤ X / 2 := by
        -- floor of negative X > -2^192 is >= -2^191
        have := Int.ediv_le_ediv (by decide : (0 : Int) < 2) (by omega : X ≤ -1)
        omega
      have : (2 : Int) ^ 192 ≤ X / 2 + 2 ^ 255 := by
        have : (2 : Int) ^ 191 ≤ 2 ^ 255 := by decide
        omega
      dsimp [K]; omega
    have hU4K : U4 = (2 * K + X % 2).toNat := by
      have h1 : (U4 : Int) = 2 * K + X % 2 := by
        dsimp [K]; omega
      have h2 : 0 ≤ 2 * K + X % 2 := by dsimp [K]; omega
      rw [← h1]
      exact (Int.toNat_of_nonneg (by omega)).symm
    have hdiv : U4 / 2 = (K % 2 ^ 192).toNat := by
      rw [hU4K]
      have hKa : 0 ≤ K := hKpos
      have hr : X % 2 < 2 := hremlt
      -- (2*K + r).toNat = 2*K.toNat + r.toNat and divide by 2
      have hKnat : (K.toNat : Int) = K := Int.toNat_of_nonneg hKpos
      have hto : (2 * K + X % 2).toNat = 2 * K.toNat + (X % 2).toNat := by
        have hnn : 0 ≤ 2 * K + X % 2 := by omega
        have hcast : ((2 * K + X % 2).toNat : Int) = 2 * K + X % 2 := Int.toNat_of_nonneg hnn
        have hrlt : (X % 2).toNat < 2 := by omega
        have hrcast : ((X % 2).toNat : Int) = X % 2 := Int.toNat_of_nonneg hrem0
        omega
      rw [hto]
      have hr0or : (X % 2).toNat = 0 ∨ (X % 2).toNat = 1 := by omega
      have h1 : (2 * K.toNat + (X % 2).toNat) / 2 = K.toNat := by omega
      rw [h1]
      -- K.toNat % 2^192 = (K % 2^192).toNat
      have hmod_nn : 0 ≤ K % 2 ^ 192 := Int.emod_nonneg K (by positivity)
      have hmod_lt : K % 2 ^ 192 < 2 ^ 192 := Int.emod_lt_of_pos K (by positivity)
      have hcast : ((K.toNat % 2 ^ 192) : Int) = K % 2 ^ 192 := by
        rw [← Int.natCast_mod]
        congr 1
        exact Int.toNat_of_nonneg hKpos
      have hnat : K.toNat % 2 ^ 192 = (K % 2 ^ 192).toNat := by
        apply Int.ofNat.inj
        rw [Int.natCast_mod, Int.toNat_of_nonneg hKpos, Int.toNat_of_nonneg hmod_nn]
      rw [hnat]; rfl
    have hUeq : U = (X / 2 + 2 ^ 192).toNat := by
      dsimp [U]
      rw [hdiv]
      -- (K % 2^192).toNat = (X/2 + 2^192).toNat
      have hKmod : K % 2 ^ 192 = (X / 2) % 2 ^ 192 + 2 ^ 255 % 2 ^ 192 := by
        dsimp [K]
        rw [Int.add_emod, Int.add_emod]
        have : (2 : Int) ^ 255 % 2 ^ 192 = 0 := by
          have : (2 : Int) ^ 192 ∣ 2 ^ 255 := hP255dvd
          exact Int.emod_eq_zero_of_dvd this
        rw [this, add_zero]
      have hXhalf_lo : -(2 : Int) ^ 191 ≤ X / 2 := by
        have := Int.ediv_le_ediv (by decide : (0 : Int) < 2) (by omega : X ≤ -1)
        omega
      have hXhalf_neg : X / 2 < 0 := by
        have := Int.ediv_lt_of_lt_mul (by decide : (0 : Int) < 2) (by omega : X < 2 * 0)
        omega
      have hXmodhalf : (X / 2) % 2 ^ 192 = X / 2 + 2 ^ 192 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hKmodval : K % 2 ^ 192 = X / 2 + 2 ^ 192 := by
        rw [hKmod, hXmodhalf, this, add_zero]
      have hKnonneg : 0 ≤ X / 2 + 2 ^ 192 := by omega
      have htoeq : ((K % 2 ^ 192).toNat : Int) = (X / 2 + 2 ^ 192).toNat := by
        rw [Int.toNat_of_nonneg hmod_nn, hKmodval, ← Int.toNat_of_nonneg hKnonneg]
      exact_mod_cast htoeq
    -- final decode
    have hUge : 2 ^ 191 ≤ U := by
      rw [hUeq]
      have hXhalf_lo : -(2 : Int) ^ 191 ≤ X / 2 := by
        have := Int.ediv_le_ediv (by decide : (0 : Int) < 2) (by omega : X ≤ -1)
        omega
      have hXhalf_neg : X / 2 < 0 := by
        have := Int.ediv_lt_of_lt_mul (by decide : (0 : Int) < 2) (by omega : X < 2 * 0)
        omega
      have hval : (X / 2 + 2 ^ 192).toNat = X / 2 + 2 ^ 192 := by
        exact Int.toNat_of_nonneg (by omega)
      rw [hval]; omega
    have hUnot : ¬(U < 2 ^ 191) := by omega
    rw [if_neg hUnot]
    rw [hUeq]
    have hval : (X / 2 + 2 ^ 192).toNat = X / 2 + 2 ^ 192 := by
      exact Int.toNat_of_nonneg (by omega)
    rw [hval]
    omega

private theorem getS_half_of_words {s sf : State} {src dst : Nat} {X : Int}
    (hw0 : rdW sf dst = (rdW s src >>> (1 : BitVec 6).toNat) |||
      (rdW s (src + 8) <<< (63 : BitVec 6).toNat))
    (hw1 : rdW sf (dst + 8) = (rdW s (src + 8) >>> (1 : BitVec 6).toNat) |||
      (rdW s (src + 16) <<< (63 : BitVec 6).toNat))
    (hw2 : rdW sf (dst + 16) = (rdW s (src + 16) >>> (1 : BitVec 6).toNat) |||
      (rdW s (src + 24) <<< (63 : BitVec 6).toNat))
    (hX : getS s src FP_L_W = X)
    (hXlo : -(2 ^ 192 : Int) < X) (hXhi : X < 2 ^ 192) :
    getS sf dst FP_L_MU = X / 2 := by
  have hLMU : FP_L_MU = 3 := rfl
  have hLW : FP_L_W = 5 := rfl
  have hU_sf : getU sf dst FP_L_MU =
      (rdW sf dst).toNat + (rdW sf (dst + 8)).toNat * 2 ^ 64 +
        (rdW sf (dst + 16)).toNat * 2 ^ 128 := by
    rw [hLMU]; simp [getU, Finset.sum_range_succ]
    ring
  set w0 := rdW s src
  set w1 := rdW s (src + 8)
  set w2 := rdW s (src + 16)
  set w3 := rdW s (src + 24)
  set U4 := w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192
  have hU4eq : getU s src 4 = U4 := by
    simp [getU, Finset.sum_range_succ, U4, w0, w1, w2, w3]
    ring
  let q0 := w0.toNat / 2; let r0 := w0.toNat % 2
  let q1 := w1.toNat / 2; let r1 := w1.toNat % 2
  let q2 := w2.toNat / 2; let r2 := w2.toNat % 2
  let q3 := w3.toNat / 2; let r3 := w3.toNat % 2
  let V := (q0 + r1 * 2 ^ 63) + (q1 + r2 * 2 ^ 63) * 2 ^ 64 +
      (q2 + r3 * 2 ^ 63) * 2 ^ 128
  have hw0d : w0.toNat = 2 * q0 + r0 := (Nat.div_add_mod w0.toNat 2).symm
  have hw1d : w1.toNat = 2 * q1 + r1 := (Nat.div_add_mod w1.toNat 2).symm
  have hw2d : w2.toNat = 2 * q2 + r2 := (Nat.div_add_mod w2.toNat 2).symm
  have hw3d : w3.toNat = 2 * q3 + r3 := (Nat.div_add_mod w3.toNat 2).symm
  have r0lt : r0 < 2 := Nat.mod_lt _ (by decide)
  have r1lt : r1 < 2 := Nat.mod_lt _ (by decide)
  have r2lt : r2 < 2 := Nat.mod_lt _ (by decide)
  have r3lt : r3 < 2 := Nat.mod_lt _ (by decide)
  have h0lt : w0.toNat < 2 ^ 64 := w0.isLt
  have h1lt : w1.toNat < 2 ^ 64 := w1.isLt
  have h2lt : w2.toNat < 2 ^ 64 := w2.isLt
  have h3lt : w3.toNat < 2 ^ 64 := w3.isLt
  have hq0 : q0 < 2 ^ 63 := by dsimp [q0]; omega
  have hq1 : q1 < 2 ^ 63 := by dsimp [q1]; omega
  have hq2 : q2 < 2 ^ 63 := by dsimp [q2]; omega
  have hq3 : q3 < 2 ^ 63 := by dsimp [q3]; omega
  have hVlt : V < 2 ^ 192 := by
    have hv0 : q0 + r1 * 2 ^ 63 < 2 ^ 64 := by
      have : r1 * 2 ^ 63 < 2 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right r1lt (by decide)
      have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    have hv1 : q1 + r2 * 2 ^ 63 < 2 ^ 64 := by
      have : r2 * 2 ^ 63 < 2 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right r2lt (by decide)
      have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    have hv2 : q2 + r3 * 2 ^ 63 < 2 ^ 64 := by
      have : r3 * 2 ^ 63 < 2 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right r3lt (by decide)
      have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    -- expand V
    have hVeq : V = (q0 + r1 * 2 ^ 63) + (q1 + r2 * 2 ^ 63) * 2 ^ 64 +
        (q2 + r3 * 2 ^ 63) * 2 ^ 128 := rfl
    have h1 : (q1 + r2 * 2 ^ 63) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul_of_pos_right hv1 (by decide)
    have h2 : (q2 + r3 * 2 ^ 63) * 2 ^ 128 < 2 ^ 64 * 2 ^ 128 :=
      Nat.mul_lt_mul_of_pos_right hv2 (by decide)
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    have h192 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 128 := by decide
    omega
  have hU4V : U4 = 2 * V + r0 + q3 * 2 ^ 193 := by
    rw [show U4 = w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 from rfl]
    rw [hw0d, hw1d, hw2d, hw3d]
    dsimp [V]
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    have h193 : (2 : Nat) ^ 193 = 2 * 2 ^ 192 := by decide
    omega
  have hU4div : U4 / 2 = V + q3 * 2 ^ 192 := by
    rw [hU4V]
    have hmul : (2 : Nat) ^ 193 = 2 * 2 ^ 192 := by decide
    have hrew : r0 + 2 * V + q3 * 2 ^ 193 = r0 + (V + q3 * 2 ^ 192) * 2 := by
      rw [hmul]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.div_eq_of_lt r0lt, Nat.zero_add]
  have hVU : V = (U4 / 2) % 2 ^ 192 := by
    rw [hU4div, show V + q3 * 2 ^ 192 = V + q3 * 2 ^ 192 from rfl,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hVlt]
  -- getU sf dst 3 = V
  have hU_sf_val : getU sf dst FP_L_MU = V := by
    rw [hU_sf, hw0, hw1, hw2, bv64_shr1_or_slli63_toNat w0 w1,
        bv64_shr1_or_slli63_toNat w1 w2, bv64_shr1_or_slli63_toNat w2 w3]
    dsimp [V, q0, q1, q2, r1, r2, r3]
    ring
  have hX5 : getU s src 5 = U4 + (rdW s (src + 32)).toNat * 2 ^ 256 := by
    have h := getU_split_top s src 5 (by decide)
    rw [h]
    have h4 : getU s src (5 - 1) = U4 := by simpa using hU4eq
    rw [h4]
    norm_num
  have hcong : (U4 : Int) % (2 ^ 256 : Int) = X % (2 ^ 256 : Int) := by
    have hmod := getS_sub_getU_mod s src 5
    rw [hX, hX5] at hmod
    have hdvd320 : (2 ^ 320 : Int) ∣ (X - ((U4 : Int) + (rdW s (src + 32)).toNat * 2 ^ 256)) := by
      have h := hmod
      rw [show 64 * 5 = 320 by decide] at h
      exact Int.dvd_of_emod_eq_zero h
    have hd256 : (2 ^ 256 : Int) ∣ (2 ^ 320 : Int) := by
      refine ⟨2 ^ 64, ?_⟩; norm_num [← pow_add]
    have hdvd_a : (2 ^ 256 : Int) ∣ (X - ((U4 : Int) + (rdW s (src + 32)).toNat * 2 ^ 256)) :=
      dvd_trans hd256 hdvd320
    have hdvd_b : (2 ^ 256 : Int) ∣ ((rdW s (src + 32)).toNat * 2 ^ 256) := by
      refine ⟨(rdW s (src + 32)).toNat, by ring⟩
    have hdvd : (2 ^ 256 : Int) ∣ (X - (U4 : Int)) := by
      have heq : X - (U4 : Int) =
          (X - ((U4 : Int) + (rdW s (src + 32)).toNat * 2 ^ 256)) +
            ((rdW s (src + 32)).toNat * 2 ^ 256) := by ring
      rw [heq]; exact dvd_add hdvd_a hdvd_b
    have hzero : ((X - (U4 : Int)) % (2 ^ 256 : Int)) = 0 := Int.emod_eq_zero_of_dvd hdvd
    have hiff := Int.emod_eq_emod_iff_emod_sub_eq_zero
    have : (U4 : Int) % (2 ^ 256 : Int) = X % (2 ^ 256 : Int) := by
      have := (Int.emod_eq_emod_iff_emod_sub_eq_zero (a := X) (b := (U4 : Int)) (m := (2 ^ 256 : Int))).mpr ?_
      · exact this.symm
      · -- need (X - U4) % m = 0
        simpa [sub_eq_add_neg] using hzero
    exact this
  have hU4lt : U4 < 2 ^ 256 := by
    have h64 : w0.toNat < 2 ^ 64 := h0lt
    have h1 : w1.toNat * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right h1lt (by decide)
    have h2 : w2.toNat * 2 ^ 128 < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_right h2lt (by decide)
    have h3 : w3.toNat * 2 ^ 192 < 2 ^ 64 * 2 ^ 192 := Nat.mul_lt_mul_of_pos_right h3lt (by decide)
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    have h192 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 128 := by decide
    have h256 : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by decide
    rw [show U4 = w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 +
        w3.toNat * 2 ^ 192 from rfl]
    omega
  -- Assemble: getS sf dst 3 = signed_half of U4
  rw [hLMU] at hU_sf_val ⊢
  unfold getS at ⊢
  rw [hU_sf_val, hVU]
  have h := signed_half_mod_eq U4 X hcong hU4lt hXlo hXhi
  exact h

private theorem IsNotLeafTemp.ne_leaf {r rd : Reg} (hr : IsNotLeafTemp r)
    (hleaf : rd = .x5 ∨ rd = .x6 ∨ rd = .x7 ∨ rd = .x28 ∨ rd = .x29 ∨ rd = .x30) :
    r ≠ rd := by
  intro h; subst h
  rcases hleaf with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsNotLeafTemp] at hr

private theorem step_ld_leaf {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 false = true)
    (hleaf : rd = .x5 ∨ rd = .x6 ∨ rd = .x7 ∨ rd = .x28 ∨ rd = .x29 ∨ rd = .x30) :
    ∃ s' : State, GuardedRunsLe regions s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rdW s addr ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) := by
  obtain ⟨s', hr, hpc', hm, hrd, hoth⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := idx) (rd := rd) (rs1 := rs1) (off := off) (addr := addr)
    hidx hpc hdec haddr hmem halign hperm (by rcases hleaf with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  refine ⟨s', hr, hpc', hm, hrd, fun r hr' => hoth r (IsNotLeafTemp.ne_leaf hr' hleaf)⟩

private theorem step_sd_leaf {regions : MemoryRegions} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 true = true) :
    ∃ s' : State, GuardedRunsLe regions s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      rdW s' addr = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ addr → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_sd_ex (regions := regions) (s := s) (idx := idx) (rs1 := rs1) (rs2 := rs2)
    (off := off) (addr := addr) hidx hpc hdec haddr hmem halign hperm

private theorem step_srli1_bv {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {v : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 (1 : BitVec 6))))
    (hrs1 : s.getReg rs1 = v)
    (hleaf : rd = .x5 ∨ rd = .x6 ∨ rd = .x7 ∨ rd = .x28 ∨ rd = .x29 ∨ rd = .x30) :
    ∃ s' : State, GuardedRunsLe regions s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v >>> (1 : BitVec 6).toNat ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) := by
  have hrd : rd ≠ .x0 := by rcases hleaf with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨s', hr, hpc', hm, hrdv, hoth⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := rd) (val := v >>> (1 : BitVec 6).toNat) hidx hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1]) hrd
  refine ⟨s', by simpa only [instructionCycles] using hr, hpc', hm, hrdv,
    fun r hr' => hoth r (IsNotLeafTemp.ne_leaf hr' hleaf)⟩

private theorem step_slli63_bv {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {v : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (63 : BitVec 6))))
    (hrs1 : s.getReg rs1 = v)
    (hleaf : rd = .x5 ∨ rd = .x6 ∨ rd = .x7 ∨ rd = .x28 ∨ rd = .x29 ∨ rd = .x30) :
    ∃ s' : State, GuardedRunsLe regions s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v <<< (63 : BitVec 6).toNat ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) := by
  have hrd : rd ≠ .x0 := by rcases hleaf with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨s', hr, hpc', hm, hrdv, hoth⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := rd) (val := v <<< (63 : BitVec 6).toNat) hidx hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1]) hrd
  refine ⟨s', by simpa only [instructionCycles] using hr, hpc', hm, hrdv,
    fun r hr' => hoth r (IsNotLeafTemp.ne_leaf hr' hleaf)⟩

private theorem step_or_bv {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {a b : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = a) (hrs2 : s.getReg rs2 = b)
    (hleaf : rd = .x5 ∨ rd = .x6 ∨ rd = .x7 ∨ rd = .x28 ∨ rd = .x29 ∨ rd = .x30) :
    ∃ s' : State, GuardedRunsLe regions s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = a ||| b ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) := by
  have hrd : rd ≠ .x0 := by rcases hleaf with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨s', hr, hpc', hm, hrdv, hoth⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := rd) (val := a ||| b) hidx hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2]) hrd
  refine ⟨s', by simpa only [instructionCycles] using hr, hpc', hm, hrdv,
    fun r hr' => hoth r (IsNotLeafTemp.ne_leaf hr' hleaf)⟩

/-- Execute the half-scale table write tail (`804 -> 978..994 -> 805`). -/
theorem run_mu_half_write {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {i j : Nat} {X : Int} {s : State}
    (hregs : FPRegs lay s)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 804))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (lay.muAddr i j))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (lay.muRowAddr j))
    (hmu_ok : BufOk regions (lay.muAddr i j) FP_L_MU true)
    (hmur_ok : BufOk regions (lay.muRowAddr j) FP_L_W false)
    (hX : getS s (lay.muRowAddr j) FP_L_W = X)
    (hXlo : -(2 ^ 192 : Int) < X) (hXhi : X < 2 ^ 192) :
    ∃ sf : State, GuardedRunsLe regions s sf 18 18 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 805) ∧
      FPRegs lay sf ∧
      (∀ a, a < 2 ^ 64 →
        (a < lay.muAddr i j ∨ lay.muAddr i j + 8 * FP_L_MU ≤ a) →
        rdW sf a = rdW s a) ∧
      getS sf (lay.muAddr i j) FP_L_MU = X / 2 := by
  set dst := lay.muAddr i j
  set src := lay.muRowAddr j
  have hLMU : FP_L_MU = 3 := rfl
  have hLW : FP_L_W = 5 := rfl
  -- source/dest BufOk facts
  have hsrc0 : src + 8 * 0 + 8 ≤ MEMORY_BYTES ∧ (src + 8 * 0) % 8 = 0 ∧
      regions.permits image (src + 8 * 0) 8 false = true := hmur_ok.word (by decide)
  have hsrc1 : src + 8 * 1 + 8 ≤ MEMORY_BYTES ∧ (src + 8 * 1) % 8 = 0 ∧
      regions.permits image (src + 8 * 1) 8 false = true := hmur_ok.word (by decide)
  have hsrc2 : src + 8 * 2 + 8 ≤ MEMORY_BYTES ∧ (src + 8 * 2) % 8 = 0 ∧
      regions.permits image (src + 8 * 2) 8 false = true := hmur_ok.word (by decide)
  have hsrc3 : src + 8 * 3 + 8 ≤ MEMORY_BYTES ∧ (src + 8 * 3) % 8 = 0 ∧
      regions.permits image (src + 8 * 3) 8 false = true := hmur_ok.word (by decide)
  have hdst0 : dst + 8 * 0 + 8 ≤ MEMORY_BYTES ∧ (dst + 8 * 0) % 8 = 0 ∧
      regions.permits image (dst + 8 * 0) 8 true = true := hmu_ok.word (by decide)
  have hdst1 : dst + 8 * 1 + 8 ≤ MEMORY_BYTES ∧ (dst + 8 * 1) % 8 = 0 ∧
      regions.permits image (dst + 8 * 1) 8 true = true := hmu_ok.word (by decide)
  have hdst2 : dst + 8 * 2 + 8 ≤ MEMORY_BYTES ∧ (dst + 8 * 2) % 8 = 0 ∧
      regions.permits image (dst + 8 * 2) 8 true = true := hmu_ok.word (by decide)
  -- 804: J 978
  obtain ⟨a1, r1, hpc1, hm1, hr1⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 804) (target := 978) (by omega) hpc dec_804
    (pc_jal_fwd (idx := 804) (off := 696) (target := 978) (by decide) (by decide))
  -- 978..981: LD x5,x6,x7,x28
  obtain ⟨a2, r2, hpc2, hm2, hx5_2, hk2⟩ := step_ld_leaf (regions := regions) (s := a1)
    (idx := 978) (rd := .x5) (rs1 := .x11) (addr := src) (by omega) hpc1 dec_978
    (by rw [(hr1 .x11 (by decide)).trans hx11, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
        bv64_add_sext12_nat (by decide), Nat.add_zero])
    hsrc0.1 hsrc0.2.1 hsrc0.2.2 (by decide)
  obtain ⟨a3, r3, hpc3, hm3, hx6_3, hk3⟩ := step_ld_leaf (regions := regions) (s := a2)
    (idx := 979) (rd := .x6) (rs1 := .x11) (addr := src + 8) (by omega) hpc2 dec_979
    (by rw [(hk2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11),
        show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
        bv64_add_sext12_nat (by decide)])
    (by simpa using hsrc1.1) (by simpa using hsrc1.2.1) (by simpa using hsrc1.2.2) (by decide)
  obtain ⟨a4, r4, hpc4, hm4, hx7_4, hk4⟩ := step_ld_leaf (regions := regions) (s := a3)
    (idx := 980) (rd := .x7) (rs1 := .x11) (addr := src + 16) (by omega) hpc3 dec_980
    (by rw [(hk3 .x11 (by decide)).trans ((hk2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)),
        show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl,
        bv64_add_sext12_nat (by decide)])
    (by simpa using hsrc2.1) (by simpa using hsrc2.2.1) (by simpa using hsrc2.2.2) (by decide)
  obtain ⟨a5, r5, hpc5, hm5, hx28_5, hk5⟩ := step_ld_leaf (regions := regions) (s := a4)
    (idx := 981) (rd := .x28) (rs1 := .x11) (addr := src + 24) (by omega) hpc4 dec_981
    (by rw [(hk4 .x11 (by decide)).trans ((hk3 .x11 (by decide)).trans ((hk2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))),
        show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
        bv64_add_sext12_nat (by decide)])
    (by simpa using hsrc3.1) (by simpa using hsrc3.2.1) (by simpa using hsrc3.2.2) (by decide)
  have hm5_s : a5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  -- values of loaded registers
  have hv5 : a5.getReg .x5 = rdW s src := by
    rw [hx5_2, show rdW a1 src = rdW s src from rdW_of_mem_eq hm1 _]
  have hv6 : a5.getReg .x6 = rdW s (src + 8) := by
    rw [hx6_3, show rdW a2 (src + 8) = rdW s (src + 8) from
      rdW_of_mem_eq (hm2.trans hm1) _]
  have hv7 : a5.getReg .x7 = rdW s (src + 16) := by
    rw [hx7_4, show rdW a3 (src + 16) = rdW s (src + 16) from
      rdW_of_mem_eq (hm3.trans (hm2.trans hm1)) _]
  have hv28 : a5.getReg .x28 = rdW s (src + 24) := by
    rw [hx28_5, show rdW a4 (src + 24) = rdW s (src + 24) from
      rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))) _]
  -- 982: SRLI x29, x5, 1
  obtain ⟨a6, r6, hpc6, hm6, hx29_6, hk6⟩ := step_srli1_bv (regions := regions) (s := a5)
    (idx := 982) (rd := .x29) (rs1 := .x5) (v := rdW s src) (by omega) hpc5 dec_982 hv5 (by decide)
  -- 983: SLLI x30, x6, 63
  obtain ⟨a7, r7, hpc7, hm7, hx30_7, hk7⟩ := step_slli63_bv (regions := regions) (s := a6)
    (idx := 983) (rd := .x30) (rs1 := .x6) (v := rdW s (src + 8)) (by omega) hpc6 dec_983
    ((hk6 .x6 (by decide)).trans hv6) (by decide)
  -- 984: OR x29, x29, x30 -> v0
  obtain ⟨a8, r8, hpc8, hm8, hx29_8, hk8⟩ := step_or_bv (regions := regions) (s := a7)
    (idx := 984) (rd := .x29) (rs1 := .x29) (rs2 := .x30)
    (a := rdW s src >>> (1 : BitVec 6).toNat) (b := rdW s (src + 8) <<< (63 : BitVec 6).toNat)
    (by omega) hpc7 dec_984 hx29_6 ((hk7 .x30 (by decide)).trans hx30_7) (by decide)
  -- 985: SD x29 -> dst
  obtain ⟨a9, r9, hpc9, hv0_9, hf9, hk9⟩ := step_sd_leaf (regions := regions) (s := a8)
    (idx := 985) (rs1 := .x10) (rs2 := .x29) (addr := dst) (by omega) hpc8 dec_985
    (by rw [(hk8 .x10 (by decide)).trans ((hk7 .x10 (by decide)).trans ((hk6 .x10 (by decide)).trans
        ((hk5 .x10 (by decide)).trans ((hk4 .x10 (by decide)).trans ((hk3 .x10 (by decide)).trans
          ((hk2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))))),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), Nat.add_zero])
    hdst0.1 hdst0.2.1 hdst0.2.2
  have hv0 : rdW a9 dst = (rdW s src >>> (1 : BitVec 6).toNat) |||
      (rdW s (src + 8) <<< (63 : BitVec 6).toNat) := by
    rw [hv0_9, hx29_8]
  -- 986: SRLI x29, x6, 1
  obtain ⟨b1, s1r, hpcb1, hmb1, hx29_b1, hkb1⟩ := step_srli1_bv (regions := regions) (s := a9)
    (idx := 986) (rd := .x29) (rs1 := .x6) (v := rdW s (src + 8)) (by omega) hpc9 dec_986
    ((hk9 .x6 (by decide)).trans ((hk8 .x6 (by decide)).trans ((hk7 .x6 (by decide)).trans
      ((hk6 .x6 (by decide)).trans ((hk5 .x6 (by decide)).trans hv6))))) (by decide)
  -- 987: SLLI x30, x7, 63
  obtain ⟨b2, s2r, hpcb2, hmb2, hx30_b2, hkb2⟩ := step_slli63_bv (regions := regions) (s := b1)
    (idx := 987) (rd := .x30) (rs1 := .x7) (v := rdW s (src + 16)) (by omega) hpcb1 dec_987
    ((hkb1 .x7 (by decide)).trans ((hk9 .x7 (by decide)).trans ((hk8 .x7 (by decide)).trans
      ((hk7 .x7 (by decide)).trans ((hk6 .x7 (by decide)).trans ((hk5 .x7 (by decide)).trans hv7)))))) (by decide)
  -- 988: OR x29, x29, x30 -> v1
  obtain ⟨b3, s3r, hpcb3, hmb3, hx29_b3, hkb3⟩ := step_or_bv (regions := regions) (s := b2)
    (idx := 988) (rd := .x29) (rs1 := .x29) (rs2 := .x30)
    (a := rdW s (src + 8) >>> (1 : BitVec 6).toNat) (b := rdW s (src + 16) <<< (63 : BitVec 6).toNat)
    (by omega) hpcb2 dec_988 hx29_b1 ((hkb2 .x30 (by decide)).trans hx30_b2) (by decide)
  -- 989: SD x29 -> dst+8
  obtain ⟨b4, s4r, hpcb4, hv1_b4, hfb4, hkb4⟩ := step_sd_leaf (regions := regions) (s := b3)
    (idx := 989) (rs1 := .x10) (rs2 := .x29) (addr := dst + 8) (by omega) hpcb3 dec_989
    (by rw [(hkb3 .x10 (by decide)).trans ((hkb2 .x10 (by decide)).trans ((hkb1 .x10 (by decide)).trans
        ((hk9 .x10 (by decide)).trans ((hk8 .x10 (by decide)).trans ((hk7 .x10 (by decide)).trans
          ((hk6 .x10 (by decide)).trans ((hk5 .x10 (by decide)).trans ((hk4 .x10 (by decide)).trans
            ((hk3 .x10 (by decide)).trans ((hk2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))))))),
        show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hdst1.1) (by simpa using hdst1.2.1) (by simpa using hdst1.2.2)
  have hv1 : rdW b4 (dst + 8) = (rdW s (src + 8) >>> (1 : BitVec 6).toNat) |||
      (rdW s (src + 16) <<< (63 : BitVec 6).toNat) := by
    rw [hv1_b4, hx29_b3]
  -- 990: SRLI x29, x7, 1
  obtain ⟨c1, s1c, hpcc1, hmc1, hx29_c1, hkc1⟩ := step_srli1_bv (regions := regions) (s := b4)
    (idx := 990) (rd := .x29) (rs1 := .x7) (v := rdW s (src + 16)) (by omega) hpcb4 dec_990
    ((hkb4 .x7 (by decide)).trans ((hkb3 .x7 (by decide)).trans ((hkb2 .x7 (by decide)).trans
      ((hkb1 .x7 (by decide)).trans ((hk9 .x7 (by decide)).trans ((hk8 .x7 (by decide)).trans
        ((hk7 .x7 (by decide)).trans ((hk6 .x7 (by decide)).trans ((hk5 .x7 (by decide)).trans hv7))))))))) (by decide)
  -- 991: SLLI x30, x28, 63
  obtain ⟨c2, s2c, hpcc2, hmc2, hx30_c2, hkc2⟩ := step_slli63_bv (regions := regions) (s := c1)
    (idx := 991) (rd := .x30) (rs1 := .x28) (v := rdW s (src + 24)) (by omega) hpcc1 dec_991
    ((hkc1 .x28 (by decide)).trans ((hkb4 .x28 (by decide)).trans ((hkb3 .x28 (by decide)).trans
      ((hkb2 .x28 (by decide)).trans ((hkb1 .x28 (by decide)).trans ((hk9 .x28 (by decide)).trans
        ((hk8 .x28 (by decide)).trans ((hk7 .x28 (by decide)).trans ((hk6 .x28 (by decide)).trans
          ((hk5 .x28 (by decide)).trans hv28)))))))))) (by decide)
  -- 992: OR x29, x29, x30 -> v2
  obtain ⟨c3, s3c, hpcc3, hmc3, hx29_c3, hkc3⟩ := step_or_bv (regions := regions) (s := c2)
    (idx := 992) (rd := .x29) (rs1 := .x29) (rs2 := .x30)
    (a := rdW s (src + 16) >>> (1 : BitVec 6).toNat) (b := rdW s (src + 24) <<< (63 : BitVec 6).toNat)
    (by omega) hpcc2 dec_992 hx29_c1 ((hkc2 .x30 (by decide)).trans hx30_c2) (by decide)
  -- 993: SD x29 -> dst+16
  obtain ⟨c4, s4c, hpcc4, hv2_c4, hfc4, hkc4⟩ := step_sd_leaf (regions := regions) (s := c3)
    (idx := 993) (rs1 := .x10) (rs2 := .x29) (addr := dst + 16) (by omega) hpcc3 dec_993
    (by rw [(hkc3 .x10 (by decide)).trans ((hkc2 .x10 (by decide)).trans ((hkc1 .x10 (by decide)).trans
        ((hkb4 .x10 (by decide)).trans ((hkb3 .x10 (by decide)).trans ((hkb2 .x10 (by decide)).trans
          ((hkb1 .x10 (by decide)).trans ((hk9 .x10 (by decide)).trans ((hk8 .x10 (by decide)).trans
            ((hk7 .x10 (by decide)).trans ((hk6 .x10 (by decide)).trans ((hk5 .x10 (by decide)).trans
              ((hk4 .x10 (by decide)).trans ((hk3 .x10 (by decide)).trans ((hk2 .x10 (by decide)).trans
                ((hr1 .x10 (by decide)).trans hx10)))))))))))))),
        show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hdst2.1) (by simpa using hdst2.2.1) (by simpa using hdst2.2.2)
  have hv2 : rdW c4 (dst + 16) = (rdW s (src + 16) >>> (1 : BitVec 6).toNat) |||
      (rdW s (src + 24) <<< (63 : BitVec 6).toNat) := by
    rw [hv2_c4, hx29_c3]
  -- 994: J 805
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := c4)
    (idx := 994) (target := 805) (by omega) hpcc4 dec_994
    (pc_jal_bwd (idx := 994) (off := 2096396) (target := 805) (by decide) (by decide) (by omega) (by decide))
  -- memory frame
  have hmem_all : ∀ a, a < 2 ^ 64 →
      (a < dst ∨ dst + 8 * FP_L_MU ≤ a) → rdW sf a = rdW s a := by
    intro a ha hdisj
    have hne0 : a ≠ dst := by omega
    have hne1 : a ≠ dst + 8 := by omega
    have hne2 : a ≠ dst + 16 := by omega
    -- chain back through the three SDs
    have h1 : rdW sf a = rdW c4 a := rdW_of_mem_eq hmf a
    have h2 : rdW c4 a = rdW c3 a := hfc4 a ha (by simpa using hne2)
    have h3 : rdW c3 a = rdW c2 a := rdW_of_mem_eq hmc3 a
    have h4 : rdW c2 a = rdW c1 a := rdW_of_mem_eq hmc2 a
    have h5 : rdW c1 a = rdW b4 a := rdW_of_mem_eq hmc1 a
    have h6 : rdW b4 a = rdW b3 a := hfb4 a ha (by simpa using hne1)
    have h7 : rdW b3 a = rdW b2 a := rdW_of_mem_eq hmb3 a
    have h8 : rdW b2 a = rdW b1 a := rdW_of_mem_eq hmb2 a
    have h9 : rdW b1 a = rdW a9 a := rdW_of_mem_eq hmb1 a
    have h10 : rdW a9 a = rdW a8 a := hf9 a ha hne0
    have h11 : rdW a8 a = rdW a7 a := rdW_of_mem_eq hm8 a
    have h12 : rdW a7 a = rdW a6 a := rdW_of_mem_eq hm7 a
    have h13 : rdW a6 a = rdW a5 a := rdW_of_mem_eq hm6 a
    have h14 : rdW a5 a = rdW s a := rdW_of_mem_eq hm5_s a
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  -- FPRegs preservation: chain IsNotLeafTemp equalities across all steps
  have hkeep : ∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r := by
    intro r hr
    have h1 := hk2 r hr
    have h2 := hk3 r hr
    have h3 := hk4 r hr
    have h4 := hk5 r hr
    have h5 := hk6 r hr
    have h6 := hk7 r hr
    have h7 := hk8 r hr
    have h8 := hk9 r hr
    have h9 := hkb1 r hr
    have h10 := hkb2 r hr
    have h11 := hkb3 r hr
    have h12 := hkb4 r hr
    have h13 := hkc1 r hr
    have h14 := hkc2 r hr
    have h15 := hkc3 r hr
    have h16 := hkc4 r hr
    exact (hrf r).trans (h16.trans (h15.trans (h14.trans (h13.trans (h12.trans (h11.trans (h10.trans
      (h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans
        ((hr1 r).trans rfl)))))))))))))))))
  have hregsf : FPRegs lay sf := FPRegs.of_leaf hkeep hregs
  -- assemble run
  have hrun := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  have hrun2 := (((hrun.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
  have hrun3 := ((((hrun2.thenDo (GuardedRunsLe.of_exact r9)).thenDo s1r).thenDo s2r).thenDo s3r)
  have hrun4 := (((hrun3.thenDo s4r).thenDo s1c).thenDo s2c)
  have hrun5 := (((hrun4.thenDo s3c).thenDo s4c).thenDo (GuardedRunsLe.of_exact rf))
  have hrun_all : GuardedRunsLe regions s sf 18 18 := by
    have := hrun5.mono (by omega) (by omega)
    simpa only [mul_one] using this
  have hval : getS sf (lay.muAddr i j) FP_L_MU = X / 2 := by
    have hw0 : rdW sf dst = (rdW s src >>> (1 : BitVec 6).toNat) |||
        (rdW s (src + 8) <<< (63 : BitVec 6).toNat) := by rw [rdW_of_mem_eq hmf dst, hv0]
    have hw1 : rdW sf (dst + 8) = (rdW s (src + 8) >>> (1 : BitVec 6).toNat) |||
        (rdW s (src + 16) <<< (63 : BitVec 6).toNat) := by
      rw [rdW_of_mem_eq hmf (dst + 8), rdW_of_mem_eq hmc3 (dst + 8),
          rdW_of_mem_eq hmc2 (dst + 8), rdW_of_mem_eq hmc1 (dst + 8), hv1]
    have hw2 : rdW sf (dst + 16) = (rdW s (src + 16) >>> (1 : BitVec 6).toNat) |||
        (rdW s (src + 24) <<< (63 : BitVec 6).toNat) := by
      rw [rdW_of_mem_eq hmf (dst + 16), rdW_of_mem_eq hmc3 (dst + 16),
          rdW_of_mem_eq hmc2 (dst + 16), rdW_of_mem_eq hmc1 (dst + 16), hv2]
    exact getS_half_of_words hw0 hw1 hw2 hX hXlo hXhi
  exact ⟨sf, hrun_all, hpcf, hregsf, hmem_all, hval⟩

end HermiteSVP.Gen
