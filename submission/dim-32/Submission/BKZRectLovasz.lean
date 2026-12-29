import Submission.BKZRectPass
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0
private theorem int_abs_lt_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by
  exact_mod_cast h

private theorem int_abs_le_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| ≤ (2 : ℚ) ^ n) :
    |x| ≤ (2 : Int) ^ n := by
  exact_mod_cast h

private theorem getS_of_rdW_eq' {s s' : State} {dst src L : Nat}
    (h : ∀ t < L, rdW s' (dst + 8 * t) = rdW s (src + 8 * t)) :
    getS s' dst L = getS s src L := by
  unfold getS; rw [getU_eq_of_rdW_eq h]

/-- Exact cycle bound for `fl_lovasz` (`1162..1253`). -/
def cyRectLov (k : Nat) : Nat :=
  120 + cyRectChol k +
  4 * (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) +
  (3 + 8 * FP_L_W) + (4 + 15 * FP_L_W) + 2 * (5 + 6 * FP_L_W) + (14 + 20 * FP_L_W)

private theorem rect_lovasz_arith_bounds (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi1 : 1 ≤ i) (hi : i < k)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000) :
    let R_i := fpCholR B MU D i FP_P hi i
    let MU_im1 := fpCholMU B MU D i FP_P hi (i - 1)
    let t1 := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
    let mu2_d := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ t1 ∧ t1 < 2 ^ (64 * FP_L_W - 1)) ∧
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ mu2_d ∧ mu2_d < 2 ^ (64 * FP_L_W - 1)) ∧
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ R_i + mu2_d ∧ R_i + mu2_d < 2 ^ (64 * FP_L_W - 1)) := by
  intro R_i MU_im1 t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hP_posI : (0 : Int) < (2 : Int) ^ FP_P := by positivity
  have hfit := p.dep_chol_red_fits hk hi inv hrows hmu_i
  have hMU_err := (hfit.2.2.2.2.2.1 (i - 1) (by omega)).2
  have hRi_err := hfit.2.2.2.2.2.2 hi1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have h8i : (8 : ℚ) ^ i ≤ (8 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8im1 : (8 : ℚ) ^ (i - 1) ≤ (8 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps_i : (8 : ℚ) ^ i / (2 : ℚ) ^ FP_P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have heps_im1 : (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have hMU_abs : |(MU_im1 : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i (i - 1) hi (by omega))
      (gsMuQ B i (i - 1) hi (by omega))
    rw [sub_add_cancel] at htri
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith [hmu_i (i - 1) (by omega)]
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
    exact h1
  have hMU_sq : (MU_im1 : Int) * MU_im1 ≤ ((2 : Int) ^ FP_P) * ((2 : Int) ^ FP_P) := by
    have h2 : |MU_im1| ≤ (2 : Int) ^ FP_P := int_abs_le_pow2_of_rat' hMU_abs
    calc (MU_im1 : Int) * MU_im1 = |MU_im1| * |MU_im1| := (abs_mul_abs_self _).symm
      _ ≤ (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_le_mul h2 h2 (abs_nonneg _) (by positivity)
  have ht1_nn : 0 ≤ t1 := Int.ediv_nonneg (mul_self_nonneg _) hP_posI.le
  have ht1_le : t1 ≤ (2 : Int) ^ FP_P := by
    have h := Int.ediv_le_ediv hP_posI hMU_sq
    rwa [Int.mul_ediv_cancel _ hP_posI.ne'] at h
  have h2P_lt_W : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
    have h1 : (2 : ℚ) ^ FP_P < 2 * (2 : ℚ) ^ FP_P := by linarith
    have h2 : (2 : ℚ) ^ (64 * FP_L_MU - 1) ≤ (2 : ℚ) ^ (64 * FP_L_W - 1) :=
      pow_le_pow_right₀ (by norm_num) (by have := p.hLMU_le_W; have := p.hP_lt_LMU; omega)
    linarith [p.hMU_store_fit]
  have ht1_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ t1 ∧ t1 < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |(t1 : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      rw [abs_of_nonneg (by exact_mod_cast ht1_nn)]
      have ht1Q : (t1 : ℚ) ≤ (2 : ℚ) ^ FP_P := by exact_mod_cast ht1_le
      linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  have hgs_le_S1 : ∀ a (ha : a ≤ i), gsSqQ B a (by omega) ≤ p.S1 ^ 2 := fun a ha => by
    have hsub : gsSqQ B a (by omega) ≤ rowSqQ B a (by omega) := by
      rw [dep_rowSqQ_eq_gsSqQ_add_sum B (by omega) (fun l hl => inv.hpos l (by omega))]
      have : 0 ≤ ∑ l : Fin a, (gsMuQ B a l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (gsDot_self_nonneg _)
      linarith
    exact hsub.trans (hrows a (by omega))
  have hgs_im1_nn : 0 ≤ gsSqQ B (i - 1) (by omega) := gsDot_self_nonneg _
  have hgs_i_nn : 0 ≤ gsSqQ B i hi := gsDot_self_nonneg _
  have hD_pos : 0 < D (i - 1) := hfit.1 (i - 1) (by omega)
  have hD_le : (D (i - 1) : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have h1 : (D (i - 1) : ℚ) / (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 := by
      have htri := (abs_le.mp hD_err).2
      have hgs := hgs_le_S1 (i - 1) (by omega)
      have hmul : (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega) ≤ (1 / 10000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_im1 hgs hgs_im1_nn (by norm_num)
      linarith
    rwa [div_le_iff₀ hP_pos] at h1
  have hmu2d_nn : 0 ≤ mu2_d := Int.ediv_nonneg (mul_nonneg ht1_nn hD_pos.le) hP_posI.le
  have hmu2d_le : (mu2_d : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have h1 : t1 * D (i - 1) ≤ (2 : Int) ^ FP_P * D (i - 1) := mul_le_mul_of_nonneg_right ht1_le hD_pos.le
    have h2 : mu2_d ≤ D (i - 1) := by
      have h := Int.ediv_le_ediv hP_posI h1
      rwa [Int.mul_ediv_cancel_left _ hP_posI.ne'] at h
    exact (show (mu2_d : ℚ) ≤ (D (i - 1) : ℚ) by exact_mod_cast h2).trans hD_le
  have hRi_abs : |(R_i : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi) (gsSqQ B i hi)
    rw [sub_add_cancel, abs_of_nonneg hgs_i_nn] at htri
    have h1 : |(R_i : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by
      have hgi := hgs_le_S1 i le_rfl
      have hgim1 := hgs_le_S1 (i - 1) (by omega)
      have hRi_err' : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
          71 / 100 * ((8 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega)) := by
        simpa only [R_i, mul_assoc] using hRi_err
      have hmul : (8 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega) ≤ (1 / 10000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_i hgim1 hgs_im1_nn (by norm_num)
      linarith
    rwa [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
  have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
  have h4_le : 4 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
    have hN1 : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
    have hmul : 4 * (p.S1 ^ 2 * (2 : ℚ) ^ FP_P) ≤ (4 * (FP_N : ℚ) + 2) * (p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have hre : 4 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by linarith
    exact lt_of_le_of_lt hre p.hChol_R_fit
  have hmu2d_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ mu2_d ∧ mu2_d < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |(mu2_d : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      rw [abs_of_nonneg (by exact_mod_cast hmu2d_nn)]; linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  have hsum_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ R_i + mu2_d ∧ R_i + mu2_d < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |((R_i + mu2_d : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      push_cast
      have htri := abs_add_le (R_i : ℚ) (mu2_d : ℚ)
      have hnn_q : (0 : ℚ) ≤ (mu2_d : ℚ) := by exact_mod_cast hmu2d_nn
      rw [abs_of_nonneg hnn_q] at htri
      linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  exact ⟨ht1_fit, hmu2d_fit, hsum_fit⟩

-- =====================================================================
-- 3. Verified `fl_lovasz` (`1162..1253` -> `1254` [swap] or `1288` [pass])
-- =====================================================================

def RectLovMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 88 ∨ RectCholMod lay a ∨ MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

theorem not_rectLovMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬RectLovMod lay (lay.sb + off) := by
  intro h
  simp only [RectLovMod, RectCholMod, RectCholLoopMod, RectGramMod, RectGramLoopMod, MulsHdr, SdivHdr,
    InRange, RectLayout.slot, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
  rcases h with h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h | h
    · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · rcases h with h|h|h|h|h|h
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem not_rectLovMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬RectLovMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [RectLovMod, RectCholMod, RectCholLoopMod, RectGramMod, RectGramLoopMod, MulsHdr, SdivHdr,
    InRange, RectLayout.slot, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

theorem not_rectLovMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {r c t : Nat} (hr : r < k+1) (hc : c < k) (ht : t < FP_L_B) :
    ¬RectLovMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hrc : r * k + c + 1 ≤ (k+1) * k := by
    have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c) * FP_L_B + t < (k+1) * k * FP_L_B := by
    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
  have hlo : lay.bBase ≤ lay.bAddr r c + 8 * t := by simp only [RectLayout.bAddr]; omega
  have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
    have heq : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
      simp only [RectLayout.bAddr, RectLayout.bStride]; ring
    have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
      simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
    omega
  have hbtmp_le : lay.btmpBase ≤ lay.rBase := by simp only [RectLayout.rBase, RectLayout.dBase]; omega
  simp only [RectLovMod, RectCholMod, RectCholLoopMod, RectGramMod, RectGramLoopMod, MulsHdr, SdivHdr,
    InRange, RectLayout.slot, RectLayout.bBase, RectLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

theorem not_rectLovMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {j t : Nat} (hj : j < k+1) (ht : t < FP_L_W) :
    ¬RectLovMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [RectLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.rBase := by
    have h1 := Nat.mul_le_mul_right (8 * FP_L_W) hj
    rw [Nat.succ_mul] at h1
    simp only [RectLayout.dAddr, RectLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.slot]; omega
  simp only [RectLovMod, RectCholMod, RectCholLoopMod, RectGramMod, RectGramLoopMod, MulsHdr, SdivHdr,
    InRange, RectLayout.slot, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h hlo hslot_le
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

theorem not_rectLovMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {a b t : Nat} :
    ¬RectLovMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [RectLayout.muAddr]; omega
  simp only [RectLovMod, RectCholMod, RectCholLoopMod, RectGramMod, RectGramLoopMod, MulsHdr, SdivHdr,
    InRange, RectLayout.slot, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase,
    RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private abbrev RectLovPostCholMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

theorem not_rectLovPostCholMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {off : Nat} (hoff : off = 64) :
    ¬RectLovPostCholMod lay (lay.sb + off) := by
  intro h; subst hoff
  simp only [RectLovPostCholMod, MulsHdr, InRange, RectLayout.slot, RectLayout.tb] at h
  rcases h with h | h <;> omega

theorem not_rectLovPostCholMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {j t : Nat} :
    ¬RectLovPostCholMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [RectLayout.dAddr]; omega
  simp only [RectLovPostCholMod, MulsHdr, InRange, RectLayout.slot, RectLayout.dBase,
    RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h hlo
  rcases h with h | h <;> omega

theorem not_rectLovPostCholMod_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {j t : Nat} :
    ¬RectLovPostCholMod lay (lay.rAddr j + 8 * t) := by
  intro h
  have hlo : lay.rBase ≤ lay.rAddr j + 8 * t := by simp only [RectLayout.rAddr]; omega
  simp only [RectLovPostCholMod, MulsHdr, InRange, RectLayout.slot, RectLayout.rBase, RectLayout.dBase,
    RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h hlo
  rcases h with h | h <;> omega

theorem not_rectLovPostCholMod_muRowAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {j t : Nat} :
    ¬RectLovPostCholMod lay (lay.muRowAddr j + 8 * t) := by
  intro h
  have hlo : lay.muRowBase ≤ lay.muRowAddr j + 8 * t := by simp only [RectLayout.muRowAddr]; omega
  simp only [RectLovPostCholMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muRowBase, RectLayout.rBase,
    RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h hlo
  rcases h with h | h <;> omega

/-- Full verified `fl_lovasz` (`1162..1253`): runs reduced Cholesky (`mode = 1`), evaluates the
fixed-point Lovasz inequality, and branches to `1254` (swap) or `1288` (`fl_pass`). -/
theorem run_fl_rect_lovasz {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (hpad : padRows (fun (r : Fin (k+1)) (c : Fin k) => B r c.castSucc) = B)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2177))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 1)
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hB_mem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyRectLov k) (cyRectLov k) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectLovMod lay) ∧
      getS sf (lay.rAddr i) FP_L_W = fpCholR B MU D i FP_P hi i ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 2268) ∧
          gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
            ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega)) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * 2302) ∧
          gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi ∧
          |((fpCholR B MU D i FP_P hi i : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
            ((8 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi ∧
          (∀ t (ht : t < i),
            |((fpCholMU B MU D i FP_P hi t : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)| ≤
              4 * ((8 : ℚ) ^ t / (2 : ℚ) ^ FP_P)))) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkRows
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_W true := by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide)
  have hslot15_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot18_ok : BufOk regions (lay.slot 18) (2 * FP_L_W) true := lay.slot_ok (idx := 18) (w := 2) (by decide)
  have hslot16_sh_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
    (hslot16_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
  have hfit := p.dep_chol_red_fits hkN hi inv hrows hmu_i
  have harith := rect_lovasz_arith_bounds p hkN hi1 hi inv hrows hmu_i
  let R_i : Int := fpCholR B MU D i FP_P hi i
  let MU_im1 : Int := fpCholMU B MU D i FP_P hi (i - 1)
  let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
  let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
  -- 1162..1164: mode := 1; JAL fp_chol_row
  let s1 := s
  have r1 := GuardedRuns.zero regions image s
  have hpc1 := hpc
  have hm1 : s1.mem = s.mem := rfl
  have hx5_1 := hx5
  have hr1 : ∀ r : Reg, r ≠ .x5 → s1.getReg r = s.getReg r := fun _ _ => rfl
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2177) (addr := lay.sb + 88) (by omega) hpc1 dec_2177
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs88w.1 hs88w.2.1 hs88w.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 2178) (target := 850) (rd := .x1) (by omega) hpc2 dec_2178
    (pc_jal_bwd (idx := 2178) (off := 2091840) (target := 850) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs3 : RectRegs lay s3 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r hne.2).trans ((hr2 r).trans (hr1 r hne.1))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 88) :=
    ((MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)).trans (MemExcept.of_mem_eq hm3 _)
  let BR : Fin (k+1) → Fin k → Int := fun r c => B r c.castSucc
  have hInv : DepCholeskyInv (padRows BR) MU D i FP_P p.alpha := by rw [hpad]; exact inv
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hR4, hMUr4⟩ :=
    run_rect_chol_cert lay p BR MU D hi (Or.inr rfl) (by omega) hInv
      (by rw [hpad]; exact hrows) (by rw [hpad]; intro _; exact hmu_i) hpc3 hx1_3 hregs3
      (by rw [hmem3 (lay.sb + 64) (by omega) (by omega), h64])
      (by rw [rdW_of_mem_eq hm3 _, hwr2, hx5_1])
      (fun r c hr hc => by rw [hmem3.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega)]; exact hB_mem r c hr hc)
      (fun a ha => by rw [hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hD_mem a ha)
      (fun a b ha hb => by rw [hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hMU_mem a b ha hb)
  change padRows BR = B at hpad
  simp only [hpad] at hR4 hMUr4
  have h64_4 : rdW s4 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem4 (lay.sb + 64) (by omega) (fun h => not_rectLovMod_hdr lay (Or.inr (Or.inl rfl)) (Or.inr (Or.inl h))),
        hmem3 (lay.sb + 64) (by omega) (by omega), h64]
  have hD_im1_4 : getS s4 (lay.dAddr (i - 1)) FP_L_W = D (i - 1) := by
    rw [hmem4.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => not_rectLovMod_dAddr lay (by omega) hw (Or.inr (Or.inl h))),
        hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        hD_mem (i - 1) (by omega)]
  -- 1165..1174: bi_mul_s(slot 16, muRowAddr (i - 1), muRowAddr (i - 1), FP_L_W)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 2179) (addr := lay.sb + 64) (by omega) hpc4 dec_2179
    (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_addi_neg1_ex (idx := 2180) (rd := .x5)
    (by omega) hpcm1 dec_2180 (hx5_m1.trans h64_4) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_mul_nat_ex (idx := 2181) (rd := .x5)
    (by omega) hpcm2 dec_2181 hx5_m2 ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs4.hx18)) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_add_nat_ex (idx := 2182) (rd := .x11)
    (by omega) hpcm3 dec_2182 ((hrm3 .x25 (by decide)).trans ((hrm2 .x25 (by decide)).trans ((hrm1 .x25 (by decide)).trans hregs4.hx25))) hx5_m3 (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_addi_nat_ex (idx := 2183) (rd := .x12) (off := 0)
    (by omega) hpcm4 dec_2183 hx11_m4 (by decide) (by decide) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx10_m6, hrm6⟩ := step_li_nat_ex (idx := 2184) (rd := .x10) (rd_nat := 16)
    (by omega) hpcm5 dec_2184 (by decide) (by decide) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx10_m7, hrm7⟩ := step_mul_nat_ex (idx := 2185) (rd := .x10)
    (by omega) hpcm6 dec_2185 hx10_m6
    ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs4.hx18)))))) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_add_nat_ex (idx := 2186) (rd := .x10)
    (by omega) hpcm7 dec_2186
    ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs4.hx22))))))) hx10_m7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx13_m9, hrm9⟩ := step_addi_nat_ex (idx := 2187) (rd := .x13) (off := 0)
    (by omega) hpcm8 dec_2187
    ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hregs4.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx1_m10, hrm10⟩ := step_jal_ex (regions := regions) (s := m9)
    (idx := 2188) (target := 269) (rd := .x1) (by omega) hpcm9 dec_2188
    (pc_jal_bwd (idx := 2188) (off := 2089476) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm_m10_4 : m10.mem = s4.mem :=
    hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))
  have hregs_m10 : RectRegs lay m10 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrm10 r hne.2.2.2.2.2).trans ((hrm9 r hne.2.2.2.2.1).trans ((hrm8 r hne.2.1).trans
        ((hrm7 r hne.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.2.2.1).trans
          ((hrm4 r hne.2.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1)))))))))) hregs4
  have hmur_im1_ok := (lay.muRowAddr_ok (by omega : i - 1 < k+1)).toRead
  have hmur_ge : lay.muRowBase ≤ lay.muRowAddr (i - 1) := by simp only [RectLayout.muRowAddr]; omega
  obtain ⟨m11, rm11, hpcm11, hreg_m11, hmem_m11, hmul_m11⟩ := run_bi_mul_s (regions := regions) (s := m10)
    (dst := lay.slot 16) (pa := lay.muRowAddr (i - 1)) (pb := lay.muRowAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 2189)
    hslot16_ok hmur_im1_ok hmur_im1_ok hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hmur_ge ⊢; omega))
    (Or.inr (by simp only [RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hmur_ge ⊢; omega))
    hpcm10 hx1_m10
    ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans hx10_m8))
    ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4))))))
    (((hrm10 .x12 (by decide)).trans ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans ((hrm7 .x12 (by decide)).trans ((hrm6 .x12 (by decide)).trans hx12_m5))))) |>.trans (by simp [RectLayout.muRowAddr]))
    ((hrm10 .x13 (by decide)).trans (by simpa using hx13_m9))
    hregs_m10.hx18 hregs_m10.hx21 hregs_m10.hx22
  have hregs_m11 : RectRegs lay m11 := RectRegs.of_calleeSaved hreg_m11 hregs_m10
  have hmem_m11_4 : MemExcept s4 m11 (RectLovPostCholMod lay) :=
    (MemExcept.of_mem_eq hm_m10_4 _).trans (hmem_m11.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega)
  have hsq_m11 : getS m11 (lay.slot 16) (2 * FP_L_W) = MU_im1 * MU_im1 := by
    rw [hmul_m11, getS_of_mem_eq hm_m10_4 _ _, hMUr4 (i - 1) (by omega)]
  -- 1175..1184: bi_copy(slot 14, slot 16 + 8 * FP_P_WORDS, FP_L_W) -> slot 14 = t1
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_li_nat_ex (idx := 2189) (rd := .x10) (rd_nat := 14)
    (by omega) hpcm11 dec_2189 (by decide) (by decide) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_mul_nat_ex (idx := 2190) (rd := .x10)
    (by omega) hpcc1 dec_2190 hx10_c1 ((hrc1 .x18 (by decide)).trans hregs_m11.hx18) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_add_nat_ex (idx := 2191) (rd := .x10)
    (by omega) hpcc2 dec_2191 ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22)) hx10_c2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx6_c4, hrc4⟩ := step_li_nat_ex (idx := 2192) (rd := .x6) (rd_nat := 16)
    (by omega) hpcc3 dec_2192 (by decide) (by decide) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx6_c5, hrc5⟩ := step_mul_nat_ex (idx := 2193) (rd := .x6)
    (by omega) hpcc4 dec_2193 hx6_c4
    ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hregs_m11.hx18)))) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx6_c6, hrc6⟩ := step_add_nat_ex (idx := 2194) (rd := .x6)
    (by omega) hpcc5 dec_2194
    ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22))))) hx6_c5 (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx7_c7, hrc7⟩ := step_li_nat_ex (idx := 2195) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpcc6 dec_2195 (by decide) (by decide) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_add_nat_ex (idx := 2196) (rd := .x11)
    (by omega) hpcc7 dec_2196 ((hrc7 .x6 (by decide)).trans hx6_c6) hx7_c7 (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_addi_nat_ex (idx := 2197) (rd := .x12) (off := 0)
    (by omega) hpcc8 dec_2197
    ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hregs_m11.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9)
    (idx := 2198) (target := 99) (rd := .x1) (by omega) hpcc9 dec_2198
    (pc_jal_bwd (idx := 2198) (off := 2088756) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmc10_m11 : c10.mem = m11.mem :=
    hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))
  have hregs_c10 : RectRegs lay c10 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc10 r hne.2.2.2.2.2).trans ((hrc9 r hne.2.2.2.2.1).trans ((hrc8 r hne.2.2.2.1).trans
        ((hrc7 r hne.2.1).trans ((hrc6 r hne.1).trans ((hrc5 r hne.1).trans
          ((hrc4 r hne.1).trans ((hrc3 r hne.2.2.1).trans ((hrc2 r hne.2.2.1).trans (hrc1 r hne.2.2.1)))))))))) hregs_m11
  obtain ⟨c11, rc11, hpcc11, hreg_c11, hmem_c11, hcp_c11⟩ := run_bi_copy (regions := regions) (s := c10)
    (dst := lay.slot 14) (src := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 2199)
    hslot14_ok hslot16_sh_ok (Or.inr (Or.inl (by simp only [RectLayout.slot]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpcc10 hx1_c10
    ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))))
    ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans hx11_c8))
    ((hrc10 .x12 (by decide)).trans (by simpa using hx12_c9))
  have hregs_c11 : RectRegs lay c11 := RectRegs.of_leaf hreg_c11 hregs_c10
  have hmem_c11_4 : MemExcept s4 c11 (RectLovPostCholMod lay) :=
    (hmem_m11_4.trans (MemExcept.of_mem_eq hmc10_m11 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_c11).mono fun a ha => by
        right; simp only [InRange, RectLayout.slot] at ha ⊢; omega)
  have ht1_c11 : getS c11 (lay.slot 14) FP_L_W = t1 := by
    have hfl := getS_floor_div_pow2_eq (s := c10) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
    rw [getS_of_mem_eq hmc10_m11 (lay.slot 16) (2 * FP_L_W), hsq_m11, ← p.hP_eq] at hfl
    have htr := getS_trunc_eq (s := c10) (s' := c10) (dst := lay.slot 16 + 8 * FP_P_WORDS)
      (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
      hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact harith.1.1) (by rw [hfl]; exact harith.1.2)
    rw [hcp_c11.2, htr, hfl]
  -- 1185..1196: bi_mul_s(slot 16, slot 14, dAddr (i - 1), FP_L_W) -> slot 16 = t1 * D (i - 1)
  have h64_c11 : rdW c11 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_c11_4 (lay.sb + 64) (by omega) (not_rectLovPostCholMod_hdr lay rfl), h64_4]
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := c11)
    (idx := 2199) (addr := lay.sb + 64) (by omega) hpcc11 dec_2199
    (by rw [hregs_c11.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_addi_neg1_ex (idx := 2200) (rd := .x5)
    (by omega) hpcd1 dec_2200 (hx5_d1.trans h64_c11) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx5_d3, hrd3⟩ := step_mul_nat_ex (idx := 2201) (rd := .x5)
    (by omega) hpcd2 dec_2201 hx5_d2 ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx12_d4, hrd4⟩ := step_add_nat_ex (idx := 2202) (rd := .x12)
    (by omega) hpcd3 dec_2202 ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hregs_c11.hx23))) hx5_d3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_li_nat_ex (idx := 2203) (rd := .x10) (rd_nat := 16)
    (by omega) hpcd4 dec_2203 (by decide) (by decide) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx10_d6, hrd6⟩ := step_mul_nat_ex (idx := 2204) (rd := .x10)
    (by omega) hpcd5 dec_2204 hx10_d5
    ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18))))) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx10_d7, hrd7⟩ := step_add_nat_ex (idx := 2205) (rd := .x10)
    (by omega) hpcd6 dec_2205
    ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22)))))) hx10_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx11_d8, hrd8⟩ := step_li_nat_ex (idx := 2206) (rd := .x11) (rd_nat := 14)
    (by omega) hpcd7 dec_2206 (by decide) (by decide) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx11_d9, hrd9⟩ := step_mul_nat_ex (idx := 2207) (rd := .x11)
    (by omega) hpcd8 dec_2207 hx11_d8
    ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)))))))) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx11_d10, hrd10⟩ := step_add_nat_ex (idx := 2208) (rd := .x11)
    (by omega) hpcd9 dec_2208
    ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22))))))))) hx11_d9 (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx13_d11, hrd11⟩ := step_addi_nat_ex (idx := 2209) (rd := .x13) (off := 0)
    (by omega) hpcd10 dec_2209
    ((hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans hregs_c11.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (s := d11)
    (idx := 2210) (target := 269) (rd := .x1) (by omega) hpcd11 dec_2210
    (pc_jal_bwd (idx := 2210) (off := 2089388) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmd12_c11 : d12.mem = c11.mem :=
    hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))))))
  have hregs_d12 : RectRegs lay d12 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrd12 r hne.2.2.2.2.2).trans ((hrd11 r hne.2.2.2.2.1).trans ((hrd10 r hne.2.2.1).trans
        ((hrd9 r hne.2.2.1).trans ((hrd8 r hne.2.2.1).trans ((hrd7 r hne.2.1).trans
          ((hrd6 r hne.2.1).trans ((hrd5 r hne.2.1).trans ((hrd4 r hne.2.2.2.1).trans
            ((hrd3 r hne.1).trans ((hrd2 r hne.1).trans (hrd1 r hne.1)))))))))))) hregs_c11
  have hdim1_ok := (lay.dAddr_ok (by omega : i - 1 < k+1)).toRead
  have hdim1_ge : lay.dBase ≤ lay.dAddr (i - 1) := by simp only [RectLayout.dAddr]; omega
  obtain ⟨d13, rd13, hpcd13, hreg_d13, hmem_d13, hmul_d13⟩ := run_bi_mul_s (regions := regions) (s := d12)
    (dst := lay.slot 16) (pa := lay.slot 14) (pb := lay.dAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 2211)
    hslot16_ok hslot14_ok.toRead hdim1_ok hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inl (by simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hdim1_ge ⊢; omega))
    hpcd12 hx1_d12
    ((hrd12 .x10 (by decide)).trans ((hrd11 .x10 (by decide)).trans ((hrd10 .x10 (by decide)).trans ((hrd9 .x10 (by decide)).trans ((hrd8 .x10 (by decide)).trans hx10_d7)))))
    ((hrd12 .x11 (by decide)).trans ((hrd11 .x11 (by decide)).trans hx11_d10))
    ((hrd12 .x12 (by decide)).trans ((hrd11 .x12 (by decide)).trans ((hrd10 .x12 (by decide)).trans ((hrd9 .x12 (by decide)).trans ((hrd8 .x12 (by decide)).trans ((hrd7 .x12 (by decide)).trans ((hrd6 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans hx12_d4))))))))
    ((hrd12 .x13 (by decide)).trans (by simpa using hx13_d11))
    hregs_d12.hx18 hregs_d12.hx21 hregs_d12.hx22
  have hregs_d13 : RectRegs lay d13 := RectRegs.of_calleeSaved hreg_d13 hregs_d12
  have hmem_d13_4 : MemExcept s4 d13 (RectLovPostCholMod lay) :=
    (hmem_c11_4.trans (MemExcept.of_mem_eq hmd12_c11 _)).trans (hmem_d13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega)
  have hprod_d13 : getS d13 (lay.slot 16) (2 * FP_L_W) = t1 * D (i - 1) := by
    rw [hmul_d13, getS_of_mem_eq hmd12_c11 _ _, ht1_c11, getS_of_mem_eq hmd12_c11 _ _,
        hmem_c11_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_rectLovPostCholMod_dAddr lay), hD_im1_4]
  -- 1197..1209: bi_add(slot 15, rAddr i, slot 16 + 8 * FP_P_WORDS, FP_L_W) -> slot 15 = R_i + mu2_d
  have h64_d13 : rdW d13 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_d13_4 (lay.sb + 64) (by omega) (not_rectLovPostCholMod_hdr lay rfl), h64_4]
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := d13)
    (idx := 2211) (addr := lay.sb + 64) (by omega) hpcd13 dec_2211
    (by rw [hregs_d13.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_mul_nat_ex (idx := 2212) (rd := .x5)
    (by omega) hpce1 dec_2212 (hx5_e1.trans h64_d13) ((hre1 .x18 (by decide)).trans hregs_d13.hx18) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx11_e3, hre3⟩ := step_add_nat_ex (idx := 2213) (rd := .x11)
    (by omega) hpce2 dec_2213 ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans hregs_d13.hx24)) hx5_e2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx6_e4, hre4⟩ := step_li_nat_ex (idx := 2214) (rd := .x6) (rd_nat := 16)
    (by omega) hpce3 dec_2214 (by decide) (by decide) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_mul_nat_ex (idx := 2215) (rd := .x6)
    (by omega) hpce4 dec_2215 hx6_e4
    ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18)))) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_e6, hre6⟩ := step_add_nat_ex (idx := 2216) (rd := .x6)
    (by omega) hpce5 dec_2216
    ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22))))) hx6_e5 (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx7_e7, hre7⟩ := step_li_nat_ex (idx := 2217) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpce6 dec_2217 (by decide) (by decide) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx12_e8, hre8⟩ := step_add_nat_ex (idx := 2218) (rd := .x12)
    (by omega) hpce7 dec_2218 ((hre7 .x6 (by decide)).trans hx6_e6) hx7_e7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx10_e9, hre9⟩ := step_li_nat_ex (idx := 2219) (rd := .x10) (rd_nat := 15)
    (by omega) hpce8 dec_2219 (by decide) (by decide) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx10_e10, hre10⟩ := step_mul_nat_ex (idx := 2220) (rd := .x10)
    (by omega) hpce9 dec_2220 hx10_e9
    ((hre9 .x18 (by decide)).trans ((hre8 .x18 (by decide)).trans ((hre7 .x18 (by decide)).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18))))))))) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx10_e11, hre11⟩ := step_add_nat_ex (idx := 2221) (rd := .x10)
    (by omega) hpce10 dec_2221
    ((hre10 .x22 (by decide)).trans ((hre9 .x22 (by decide)).trans ((hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22)))))))))) hx10_e10 (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx13_e12, hre12⟩ := step_addi_nat_ex (idx := 2222) (rd := .x13) (off := 0)
    (by omega) hpce11 dec_2222
    ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hregs_d13.hx9)))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx1_e13, hre13⟩ := step_jal_ex (regions := regions) (s := e12)
    (idx := 2223) (target := 133) (rd := .x1) (by omega) hpce12 dec_2223
    (pc_jal_bwd (idx := 2223) (off := 2088792) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hme13_d13 : e13.mem = d13.mem :=
    hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))))
  have hregs_e13 : RectRegs lay e13 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hre13 r hne.2.2.2.2.2.2.2).trans ((hre12 r hne.2.2.2.2.2.2.1).trans ((hre11 r hne.2.2.2.1).trans
        ((hre10 r hne.2.2.2.1).trans ((hre9 r hne.2.2.2.1).trans ((hre8 r hne.2.2.2.2.2.1).trans
          ((hre7 r hne.2.2.1).trans ((hre6 r hne.2.1).trans ((hre5 r hne.2.1).trans
            ((hre4 r hne.2.1).trans ((hre3 r hne.2.2.2.2.1).trans ((hre2 r hne.1).trans (hre1 r hne.1))))))))))))) hregs_d13
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hri_ge : lay.rBase ≤ lay.rAddr i := by simp only [RectLayout.rAddr]; omega
  obtain ⟨e14, re14, hpce14, hreg_e14, hmem_e14, hadd_e14⟩ := run_bi_add (regions := regions) (s := e13)
    (dst := lay.slot 15) (pa := lay.rAddr i) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 2224)
    hslot15_ok hri_ok hslot16_sh_ok
    (Or.inr (Or.inl (by simp only [RectLayout.slot, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hri_ge ⊢; omega)))
    (Or.inr (Or.inl (by simp only [RectLayout.slot]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpce13 hx1_e13
    ((hre13 .x10 (by decide)).trans ((hre12 .x10 (by decide)).trans hx10_e11))
    ((hre13 .x11 (by decide)).trans ((hre12 .x11 (by decide)).trans ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans ((hre9 .x11 (by decide)).trans ((hre8 .x11 (by decide)).trans ((hre7 .x11 (by decide)).trans ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans ((hre4 .x11 (by decide)).trans hx11_e3))))))))))
    ((hre13 .x12 (by decide)).trans ((hre12 .x12 (by decide)).trans ((hre11 .x12 (by decide)).trans ((hre10 .x12 (by decide)).trans ((hre9 .x12 (by decide)).trans hx12_e8)))))
    ((hre13 .x13 (by decide)).trans (by simpa using hx13_e12))
  have hregs_e14 : RectRegs lay e14 := RectRegs.of_leaf hreg_e14 hregs_e13
  have hmem_e14_4 : MemExcept s4 e14 (RectLovPostCholMod lay) :=
    (hmem_d13_4.trans (MemExcept.of_mem_eq hme13_d13 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_e14).mono fun a ha => by
        right; simp only [InRange, RectLayout.slot] at ha ⊢; omega)
  have hsf_e14 : getS e14 (lay.slot 15) FP_L_W = R_i + mu2_d := by
    have hri_e13 : getS e13 (lay.rAddr i) FP_L_W = R_i := by
      rw [getS_of_mem_eq hme13_d13 _ _, hmem_d13_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_rectLovPostCholMod_rAddr lay),
          hR4 i (by omega)]
    have hmu2_e13 : getS e13 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W = mu2_d := by
      have hfl := getS_floor_div_pow2_eq (s := e13) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
      rw [getS_of_mem_eq hme13_d13 (lay.slot 16) (2 * FP_L_W), hprod_d13, ← p.hP_eq] at hfl
      have htr := getS_trunc_eq (s := e13) (s' := e13) (dst := lay.slot 16 + 8 * FP_P_WORDS)
        (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
        hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact harith.2.1.1) (by rw [hfl]; exact harith.2.1.2)
      rw [htr, hfl]
    have h := getS_add_of_bi_add hW_pos hadd_e14 (by rw [hri_e13, hmu2_e13]; exact harith.2.2.1) (by rw [hri_e13, hmu2_e13]; exact harith.2.2.2)
    rwa [hri_e13, hmu2_e13] at h
  -- 1210..1215: bi_set_i64(slot 14, FP_DELTA_DEN, FP_L_W)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_li_nat_ex (idx := 2224) (rd := .x10) (rd_nat := 14)
    (by omega) hpce14 dec_2224 (by decide) (by decide) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx10_f2, hrf2⟩ := step_mul_nat_ex (idx := 2225) (rd := .x10)
    (by omega) hpcf1 dec_2225 hx10_f1 ((hrf1 .x18 (by decide)).trans hregs_e14.hx18) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx10_f3, hrf3⟩ := step_add_nat_ex (idx := 2226) (rd := .x10)
    (by omega) hpcf2 dec_2226 ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hregs_e14.hx22)) hx10_f2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx11_f4, hrf4⟩ := step_li_nat_ex (idx := 2227) (rd := .x11) (rd_nat := FP_DELTA_DEN)
    (by omega) hpcf3 dec_2227 (by decide) (by decide) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx12_f5, hrf5⟩ := step_addi_nat_ex (idx := 2228) (rd := .x12) (off := 0)
    (by omega) hpcf4 dec_2228
    ((hrf4 .x9 (by decide)).trans ((hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9 (by decide)).trans hregs_e14.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx1_f6, hrf6⟩ := step_jal_ex (regions := regions) (s := f5)
    (idx := 2229) (target := 109) (rd := .x1) (by omega) hpcf5 dec_2229
    (pc_jal_bwd (idx := 2229) (off := 2088672) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmf6_e14 : f6.mem = e14.mem := hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))
  have hregs_f6 : RectRegs lay f6 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf6 r hne.2.2.2).trans ((hrf5 r hne.2.2.1).trans ((hrf4 r hne.2.1).trans
        ((hrf3 r hne.1).trans ((hrf2 r hne.1).trans (hrf1 r hne.1)))))) hregs_e14
  obtain ⟨f7, rf7, hpcf7, hreg_f7, hmem_f7, hset_f7⟩ := run_bi_set_i64 (regions := regions) (s := f6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 2230) (val := BitVec.ofNat 64 FP_DELTA_DEN)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpcf6 hx1_f6
    ((hrf6 .x10 (by decide)).trans ((hrf5 .x10 (by decide)).trans ((hrf4 .x10 (by decide)).trans hx10_f3)))
    ((hrf6 .x11 (by decide)).trans ((hrf5 .x11 (by decide)).trans hx11_f4))
    ((hrf6 .x12 (by decide)).trans (by simpa using hx12_f5))
  have hregs_f7 : RectRegs lay f7 := RectRegs.of_leaf hreg_f7 hregs_f6
  have hden_f7 : getS f7 (lay.slot 14) FP_L_W = (FP_DELTA_DEN : Int) := by
    rw [hset_f7]; exact by decide
  have hsf_f7 : getS f7 (lay.slot 15) FP_L_W = R_i + mu2_d := by
    rw [hmem_f7.getS_eq hslot15_ok.lt_pow64 (Or.inr (by simp only [RectLayout.slot]; omega)),
        getS_of_mem_eq hmf6_e14 _ _, hsf_e14]
  have hmem_f7_4 : MemExcept s4 f7 (RectLovPostCholMod lay) :=
    (hmem_e14_4.trans (MemExcept.of_mem_eq hmf6_e14 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_f7).mono fun a ha => by
        right; simp only [InRange, RectLayout.slot] at ha ⊢; omega)
  -- 1216..1226: bi_mul_s(slot 16, slot 15, slot 14, FP_L_W) -> slot 16 = (R_i + mu2_d) * FP_DELTA_DEN
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_li_nat_ex (idx := 2230) (rd := .x10) (rd_nat := 16)
    (by omega) hpcf7 dec_2230 (by decide) (by decide) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx10_g2, hrg2⟩ := step_mul_nat_ex (idx := 2231) (rd := .x10)
    (by omega) hpcg1 dec_2231 hx10_g1 ((hrg1 .x18 (by decide)).trans hregs_f7.hx18) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx10_g3, hrg3⟩ := step_add_nat_ex (idx := 2232) (rd := .x10)
    (by omega) hpcg2 dec_2232 ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)) hx10_g2 (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx11_g4, hrg4⟩ := step_li_nat_ex (idx := 2233) (rd := .x11) (rd_nat := 15)
    (by omega) hpcg3 dec_2233 (by decide) (by decide) (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx11_g5, hrg5⟩ := step_mul_nat_ex (idx := 2234) (rd := .x11)
    (by omega) hpcg4 dec_2234 hx11_g4
    ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18)))) (by decide)
  obtain ⟨g6, rg6, hpcg6, hmg6, hx11_g6, hrg6⟩ := step_add_nat_ex (idx := 2235) (rd := .x11)
    (by omega) hpcg5 dec_2235
    ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22))))) hx11_g5 (by decide)
  obtain ⟨g7, rg7, hpcg7, hmg7, hx12_g7, hrg7⟩ := step_li_nat_ex (idx := 2236) (rd := .x12) (rd_nat := 14)
    (by omega) hpcg6 dec_2236 (by decide) (by decide) (by decide)
  obtain ⟨g8, rg8, hpcg8, hmg8, hx12_g8, hrg8⟩ := step_mul_nat_ex (idx := 2237) (rd := .x12)
    (by omega) hpcg7 dec_2237 hx12_g7
    ((hrg7 .x18 (by decide)).trans ((hrg6 .x18 (by decide)).trans ((hrg5 .x18 (by decide)).trans ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18))))))) (by decide)
  obtain ⟨g9, rg9, hpcg9, hmg9, hx12_g9, hrg9⟩ := step_add_nat_ex (idx := 2238) (rd := .x12)
    (by omega) hpcg8 dec_2238
    ((hrg8 .x22 (by decide)).trans ((hrg7 .x22 (by decide)).trans ((hrg6 .x22 (by decide)).trans ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)))))))) hx12_g8 (by decide)
  obtain ⟨g10, rg10, hpcg10, hmg10, hx13_g10, hrg10⟩ := step_addi_nat_ex (idx := 2239) (rd := .x13) (off := 0)
    (by omega) hpcg9 dec_2239
    ((hrg9 .x9 (by decide)).trans ((hrg8 .x9 (by decide)).trans ((hrg7 .x9 (by decide)).trans ((hrg6 .x9 (by decide)).trans ((hrg5 .x9 (by decide)).trans ((hrg4 .x9 (by decide)).trans ((hrg3 .x9 (by decide)).trans ((hrg2 .x9 (by decide)).trans ((hrg1 .x9 (by decide)).trans hregs_f7.hx9)))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨g11, rg11, hpcg11, hmg11, hx1_g11, hrg11⟩ := step_jal_ex (regions := regions) (s := g10)
    (idx := 2240) (target := 269) (rd := .x1) (by omega) hpcg10 dec_2240
    (pc_jal_bwd (idx := 2240) (off := 2089268) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmg11_f7 : g11.mem = f7.mem :=
    hmg11.trans (hmg10.trans (hmg9.trans (hmg8.trans (hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))))))))
  have hregs_g11 : RectRegs lay g11 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrg11 r hne.2.2.2.2).trans ((hrg10 r hne.2.2.2.1).trans ((hrg9 r hne.2.2.1).trans
        ((hrg8 r hne.2.2.1).trans ((hrg7 r hne.2.2.1).trans ((hrg6 r hne.2.1).trans
          ((hrg5 r hne.2.1).trans ((hrg4 r hne.2.1).trans ((hrg3 r hne.1).trans
            ((hrg2 r hne.1).trans (hrg1 r hne.1))))))))))) hregs_f7
  obtain ⟨g12, rg12, hpcg12, hreg_g12, hmem_g12, hmul_g12⟩ := run_bi_mul_s (regions := regions) (s := g11)
    (dst := lay.slot 16) (pa := lay.slot 15) (pb := lay.slot 14) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 2241)
    hslot16_ok hslot15_ok.toRead hslot14_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.slot]; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    hpcg11 hx1_g11
    ((hrg11 .x10 (by decide)).trans ((hrg10 .x10 (by decide)).trans ((hrg9 .x10 (by decide)).trans ((hrg8 .x10 (by decide)).trans ((hrg7 .x10 (by decide)).trans ((hrg6 .x10 (by decide)).trans ((hrg5 .x10 (by decide)).trans ((hrg4 .x10 (by decide)).trans hx10_g3))))))))
    ((hrg11 .x11 (by decide)).trans ((hrg10 .x11 (by decide)).trans ((hrg9 .x11 (by decide)).trans ((hrg8 .x11 (by decide)).trans ((hrg7 .x11 (by decide)).trans hx11_g6)))))
    ((hrg11 .x12 (by decide)).trans ((hrg10 .x12 (by decide)).trans hx12_g9))
    ((hrg11 .x13 (by decide)).trans (by simpa using hx13_g10))
    hregs_g11.hx18 hregs_g11.hx21 hregs_g11.hx22
  have hregs_g12 : RectRegs lay g12 := RectRegs.of_calleeSaved hreg_g12 hregs_g11
  have hmem_g12_4 : MemExcept s4 g12 (RectLovPostCholMod lay) :=
    (hmem_f7_4.trans (MemExcept.of_mem_eq hmg11_f7 _)).trans (hmem_g12.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega)
  have hlhs_g12 : getS g12 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmul_g12, getS_of_mem_eq hmg11_f7 _ _, hsf_f7, getS_of_mem_eq hmg11_f7 _ _, hden_f7]; ring
  -- 1227..1232: bi_set_i64(slot 14, FP_DELTA_NUM, FP_L_W)
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_li_nat_ex (idx := 2241) (rd := .x10) (rd_nat := 14)
    (by omega) hpcg12 dec_2241 (by decide) (by decide) (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx10_h2, hrh2⟩ := step_mul_nat_ex (idx := 2242) (rd := .x10)
    (by omega) hpch1 dec_2242 hx10_h1 ((hrh1 .x18 (by decide)).trans hregs_g12.hx18) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx10_h3, hrh3⟩ := step_add_nat_ex (idx := 2243) (rd := .x10)
    (by omega) hpch2 dec_2243 ((hrh2 .x22 (by decide)).trans ((hrh1 .x22 (by decide)).trans hregs_g12.hx22)) hx10_h2 (by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx11_h4, hrh4⟩ := step_li_nat_ex (idx := 2244) (rd := .x11) (rd_nat := FP_DELTA_NUM)
    (by omega) hpch3 dec_2244 (by decide) (by decide) (by decide)
  obtain ⟨h5, rh5, hpch5, hmh5, hx12_h5, hrh5⟩ := step_addi_nat_ex (idx := 2245) (rd := .x12) (off := 0)
    (by omega) hpch4 dec_2245
    ((hrh4 .x9 (by decide)).trans ((hrh3 .x9 (by decide)).trans ((hrh2 .x9 (by decide)).trans ((hrh1 .x9 (by decide)).trans hregs_g12.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨h6, rh6, hpch6, hmh6, hx1_h6, hrh6⟩ := step_jal_ex (regions := regions) (s := h5)
    (idx := 2246) (target := 109) (rd := .x1) (by omega) hpch5 dec_2246
    (pc_jal_bwd (idx := 2246) (off := 2088604) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmh6_g12 : h6.mem = g12.mem := hmh6.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1))))
  have hregs_h6 : RectRegs lay h6 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrh6 r hne.2.2.2).trans ((hrh5 r hne.2.2.1).trans ((hrh4 r hne.2.1).trans
        ((hrh3 r hne.1).trans ((hrh2 r hne.1).trans (hrh1 r hne.1)))))) hregs_g12
  obtain ⟨h7, rh7, hpch7, hreg_h7, hmem_h7, hset_h7⟩ := run_bi_set_i64 (regions := regions) (s := h6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 2247) (val := BitVec.ofNat 64 FP_DELTA_NUM)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpch6 hx1_h6
    ((hrh6 .x10 (by decide)).trans ((hrh5 .x10 (by decide)).trans ((hrh4 .x10 (by decide)).trans hx10_h3)))
    ((hrh6 .x11 (by decide)).trans ((hrh5 .x11 (by decide)).trans hx11_h4))
    ((hrh6 .x12 (by decide)).trans (by simpa using hx12_h5))
  have hregs_h7 : RectRegs lay h7 := RectRegs.of_leaf hreg_h7 hregs_h6
  have hnum_h7 : getS h7 (lay.slot 14) FP_L_W = (FP_DELTA_NUM : Int) := by
    rw [hset_h7]; exact by decide
  have hlhs_h7 : getS h7 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmem_h7.getS_eq hslot16_ok.lt_pow64 (Or.inr (by simp only [RectLayout.slot]; omega)),
        getS_of_mem_eq hmh6_g12 _ _, hlhs_g12]
  have hmem_h7_4 : MemExcept s4 h7 (RectLovPostCholMod lay) :=
    (hmem_g12_4.trans (MemExcept.of_mem_eq hmh6_g12 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_h7).mono fun a ha => by
        right; simp only [InRange, RectLayout.slot] at ha ⊢; omega)
  -- 1233..1244: bi_mul_s(slot 18, dAddr (i - 1), slot 14, FP_L_W) -> slot 18 = FP_DELTA_NUM * D (i - 1)
  have h64_h7 : rdW h7 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_h7_4 (lay.sb + 64) (by omega) (not_rectLovPostCholMod_hdr lay rfl), h64_4]
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := h7)
    (idx := 2247) (addr := lay.sb + 64) (by omega) hpch7 dec_2247
    (by rw [hregs_h7.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_addi_neg1_ex (idx := 2248) (rd := .x5)
    (by omega) hpcp1 dec_2248 (hx5_p1.trans h64_h7) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_mul_nat_ex (idx := 2249) (rd := .x5)
    (by omega) hpcp2 dec_2249 hx5_p2 ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_add_nat_ex (idx := 2250) (rd := .x11)
    (by omega) hpcp3 dec_2250 ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23 (by decide)).trans hregs_h7.hx23))) hx5_p3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx10_p5, hrp5⟩ := step_li_nat_ex (idx := 2251) (rd := .x10) (rd_nat := 18)
    (by omega) hpcp4 dec_2251 (by decide) (by decide) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx10_p6, hrp6⟩ := step_mul_nat_ex (idx := 2252) (rd := .x10)
    (by omega) hpcp5 dec_2252 hx10_p5
    ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18))))) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx10_p7, hrp7⟩ := step_add_nat_ex (idx := 2253) (rd := .x10)
    (by omega) hpcp6 dec_2253
    ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22)))))) hx10_p6 (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx12_p8, hrp8⟩ := step_li_nat_ex (idx := 2254) (rd := .x12) (rd_nat := 14)
    (by omega) hpcp7 dec_2254 (by decide) (by decide) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx12_p9, hrp9⟩ := step_mul_nat_ex (idx := 2255) (rd := .x12)
    (by omega) hpcp8 dec_2255 hx12_p8
    ((hrp8 .x18 (by decide)).trans ((hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)))))))) (by decide)
  obtain ⟨p10, rp10, hpcp10, hmp10, hx12_p10, hrp10⟩ := step_add_nat_ex (idx := 2256) (rd := .x12)
    (by omega) hpcp9 dec_2256
    ((hrp9 .x22 (by decide)).trans ((hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22))))))))) hx12_p9 (by decide)
  obtain ⟨p11, rp11, hpcp11, hmp11, hx13_p11, hrp11⟩ := step_addi_nat_ex (idx := 2257) (rd := .x13) (off := 0)
    (by omega) hpcp10 dec_2257
    ((hrp10 .x9 (by decide)).trans ((hrp9 .x9 (by decide)).trans ((hrp8 .x9 (by decide)).trans ((hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans hregs_h7.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨p12, rp12, hpcp12, hmp12, hx1_p12, hrp12⟩ := step_jal_ex (regions := regions) (s := p11)
    (idx := 2258) (target := 269) (rd := .x1) (by omega) hpcp11 dec_2258
    (pc_jal_bwd (idx := 2258) (off := 2089196) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmp12_h7 : p12.mem = h7.mem :=
    hmp12.trans (hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))))))))
  have hregs_p12 : RectRegs lay p12 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrp12 r hne.2.2.2.2.2).trans ((hrp11 r hne.2.2.2.2.1).trans ((hrp10 r hne.2.2.2.1).trans
        ((hrp9 r hne.2.2.2.1).trans ((hrp8 r hne.2.2.2.1).trans ((hrp7 r hne.2.1).trans
          ((hrp6 r hne.2.1).trans ((hrp5 r hne.2.1).trans ((hrp4 r hne.2.2.1).trans
            ((hrp3 r hne.1).trans ((hrp2 r hne.1).trans (hrp1 r hne.1)))))))))))) hregs_h7
  obtain ⟨p13, rp13, hpcp13, hreg_p13, hmem_p13, hmul_p13⟩ := run_bi_mul_s (regions := regions) (s := p12)
    (dst := lay.slot 18) (pa := lay.dAddr (i - 1)) (pb := lay.slot 14) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 2259)
    hslot18_ok hdim1_ok hslot14_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inl (by simp only [RectLayout.slot]; omega))
    (Or.inl (by simp only [RectLayout.slot]; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    (Or.inr (by simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
    hpcp12 hx1_p12
    ((hrp12 .x10 (by decide)).trans ((hrp11 .x10 (by decide)).trans ((hrp10 .x10 (by decide)).trans ((hrp9 .x10 (by decide)).trans ((hrp8 .x10 (by decide)).trans hx10_p7)))))
    ((hrp12 .x11 (by decide)).trans ((hrp11 .x11 (by decide)).trans ((hrp10 .x11 (by decide)).trans ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans ((hrp6 .x11 (by decide)).trans ((hrp5 .x11 (by decide)).trans hx11_p4))))))))
    ((hrp12 .x12 (by decide)).trans ((hrp11 .x12 (by decide)).trans hx12_p10))
    ((hrp12 .x13 (by decide)).trans (by simpa using hx13_p11))
    hregs_p12.hx18 hregs_p12.hx21 hregs_p12.hx22
  have hregs_p13 : RectRegs lay p13 := RectRegs.of_calleeSaved hreg_p13 hregs_p12
  have hmem_p13_4 : MemExcept s4 p13 (RectLovPostCholMod lay) :=
    (hmem_h7_4.trans (MemExcept.of_mem_eq hmp12_h7 _)).trans (hmem_p13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, RectLayout.slot] at h ⊢; omega)
  have hrhs_p13 : getS p13 (lay.slot 18) (2 * FP_L_W) = (FP_DELTA_NUM : Int) * D (i - 1) := by
    rw [hmul_p13, getS_of_mem_eq hmp12_h7 _ _, hmem_h7_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_rectLovPostCholMod_dAddr lay),
        hD_im1_4, getS_of_mem_eq hmp12_h7 _ _, hnum_h7]; ring
  have hlhs_p13 : getS p13 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmem_p13.getS_eq hslot16_ok.lt_pow64 (fun t ht h => by
      simp only [InRange, MulsHdr, RectLayout.slot, RectLayout.tb] at h
      rcases h with h|h|h <;> omega), getS_of_mem_eq hmp12_h7 _ _, hlhs_h7]
  -- 1245..1252: bi_cmp_s(slot 16, slot 18, 2 * FP_L_W)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_li_nat_ex (idx := 2259) (rd := .x10) (rd_nat := 16)
    (by omega) hpcp13 dec_2259 (by decide) (by decide) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_mul_nat_ex (idx := 2260) (rd := .x10)
    (by omega) hpcq1 dec_2260 hx10_q1 ((hrq1 .x18 (by decide)).trans hregs_p13.hx18) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_add_nat_ex (idx := 2261) (rd := .x10)
    (by omega) hpcq2 dec_2261 ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22)) hx10_q2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_li_nat_ex (idx := 2262) (rd := .x11) (rd_nat := 18)
    (by omega) hpcq3 dec_2262 (by decide) (by decide) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx11_q5, hrq5⟩ := step_mul_nat_ex (idx := 2263) (rd := .x11)
    (by omega) hpcq4 dec_2263 hx11_q4
    ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hregs_p13.hx18)))) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx11_q6, hrq6⟩ := step_add_nat_ex (idx := 2264) (rd := .x11)
    (by omega) hpcq5 dec_2264
    ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22))))) hx11_q5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx12_q7, hrq7⟩ := step_slli1_nat_ex (idx := 2265) (rd := .x12)
    (by omega) hpcq6 dec_2265
    ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hregs_p13.hx9))))))
    (by have := p.hW_lt; omega) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx1_q8, hrq8⟩ := step_jal_ex (regions := regions) (s := q7)
    (idx := 2266) (target := 181) (rd := .x1) (by omega) hpcq7 dec_2266
    (pc_jal_bwd (idx := 2266) (off := 2088812) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmq8_p13 : q8.mem = p13.mem :=
    hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))
  have hregs_q8 : RectRegs lay q8 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrq8 r hne.2.2.2).trans ((hrq7 r hne.2.2.1).trans ((hrq6 r hne.2.1).trans
        ((hrq5 r hne.2.1).trans ((hrq4 r hne.2.1).trans ((hrq3 r hne.1).trans
          ((hrq2 r hne.1).trans (hrq1 r hne.1)))))))) hregs_p13
  obtain ⟨q9, rq9, hpcq9, hmq9, hreg_q9, hx10_q9⟩ := run_bi_cmp_s (regions := regions) (s := q8)
    (pa := lay.slot 16) (pb := lay.slot 18) (L := 2 * FP_L_W) (ret := 2267)
    hslot16_ok.toRead hslot18_ok.toRead (by omega) (by have := p.hW_lt; omega) (by omega) hpcq8 hx1_q8
    ((hrq8 .x10 (by decide)).trans ((hrq7 .x10 (by decide)).trans ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans hx10_q3)))))
    ((hrq8 .x11 (by decide)).trans ((hrq7 .x11 (by decide)).trans hx11_q6))
    ((hrq8 .x12 (by decide)).trans hx12_q7)
  have hregs_q9 : RectRegs lay q9 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : IsNotLeafTemp r ∧ r ≠ .x10 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp [IsNotLeafTemp], by decide⟩
      exact hreg_q9 r hne.1 hne.2) hregs_q8
  have hmem_q9_4 : MemExcept s4 q9 (RectLovPostCholMod lay) :=
    hmem_p13_4.trans (MemExcept.of_mem_eq (hmq9.trans hmq8_p13) _)
  have hmem_q9_s : MemExcept s q9 (RectLovMod lay) :=
    ((hmem3.mono fun _ h => Or.inl h).trans (hmem4.mono fun _ h => Or.inr (Or.inl h))).trans
      (hmem_q9_4.mono fun _ h => Or.inr (Or.inr h))
  rw [getS_of_mem_eq hmq8_p13 _ _, hlhs_p13, getS_of_mem_eq hmq8_p13 _ _, hrhs_p13] at hx10_q9
  have hlov := dep_lovasz_sound inv hi1 hi (hmu_i (i - 1) (by omega))
    (hfit.2.2.2.2.2.2 hi1) (hfit.2.2.2.2.2.1 (i - 1) (by omega)).2
    (by exact_mod_cast p.hdelta_den_pos) (by exact_mod_cast p.hdelta_le) p.halpha_def
  -- Assemble prefix run up to q9 (1162..1252)
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3) |>.thenDo r4
  have hr_m := (((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10) |>.thenDo rm11
  have hr_c := (((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10) |>.thenDo rc11
  have hr_d := (((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo (GuardedRunsLe.of_exact rd9)).thenDo (GuardedRunsLe.of_exact rd10)).thenDo (GuardedRunsLe.of_exact rd11)).thenDo (GuardedRunsLe.of_exact rd12) |>.thenDo rd13
  have hr_e := ((((((((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo (GuardedRunsLe.of_exact re10)).thenDo (GuardedRunsLe.of_exact re11)).thenDo (GuardedRunsLe.of_exact re12)).thenDo (GuardedRunsLe.of_exact re13) |>.thenDo re14
  have hr_f := (((((GuardedRunsLe.of_exact rf1).thenDo (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo (GuardedRunsLe.of_exact rf4)).thenDo (GuardedRunsLe.of_exact rf5)).thenDo (GuardedRunsLe.of_exact rf6) |>.thenDo rf7
  have hr_g := ((((((((((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3)).thenDo (GuardedRunsLe.of_exact rg4)).thenDo (GuardedRunsLe.of_exact rg5)).thenDo (GuardedRunsLe.of_exact rg6)).thenDo (GuardedRunsLe.of_exact rg7)).thenDo (GuardedRunsLe.of_exact rg8)).thenDo (GuardedRunsLe.of_exact rg9)).thenDo (GuardedRunsLe.of_exact rg10)).thenDo (GuardedRunsLe.of_exact rg11) |>.thenDo rg12
  have hr_h := (((((GuardedRunsLe.of_exact rh1).thenDo (GuardedRunsLe.of_exact rh2)).thenDo (GuardedRunsLe.of_exact rh3)).thenDo (GuardedRunsLe.of_exact rh4)).thenDo (GuardedRunsLe.of_exact rh5)).thenDo (GuardedRunsLe.of_exact rh6) |>.thenDo rh7
  have hr_p := (((((((((((GuardedRunsLe.of_exact rp1).thenDo (GuardedRunsLe.of_exact rp2)).thenDo (GuardedRunsLe.of_exact rp3)).thenDo (GuardedRunsLe.of_exact rp4)).thenDo (GuardedRunsLe.of_exact rp5)).thenDo (GuardedRunsLe.of_exact rp6)).thenDo (GuardedRunsLe.of_exact rp7)).thenDo (GuardedRunsLe.of_exact rp8)).thenDo (GuardedRunsLe.of_exact rp9)).thenDo (GuardedRunsLe.of_exact rp10)).thenDo (GuardedRunsLe.of_exact rp11)).thenDo (GuardedRunsLe.of_exact rp12) |>.thenDo rp13
  have hr_q := (((((((GuardedRunsLe.of_exact rq1).thenDo (GuardedRunsLe.of_exact rq2)).thenDo (GuardedRunsLe.of_exact rq3)).thenDo (GuardedRunsLe.of_exact rq4)).thenDo (GuardedRunsLe.of_exact rq5)).thenDo (GuardedRunsLe.of_exact rq6)).thenDo (GuardedRunsLe.of_exact rq7)).thenDo (GuardedRunsLe.of_exact rq8) |>.thenDo rq9
  have hr_all := ((((((((hr_pre.thenDo hr_m).thenDo hr_c).thenDo hr_d).thenDo hr_e).thenDo hr_f).thenDo hr_g).thenDo hr_h).thenDo hr_p).thenDo hr_q
  -- 1253: BGE x10, x0, fl_pass (1288)
  by_cases hlt : (FP_DELTA_DEN : Int) * (R_i + mu2_d) < (FP_DELTA_NUM : Int) * D (i - 1)
  · -- Swap branch: x10 = -1, BGE not taken -> pc = 1254
    have hx10_neg : q9.getReg .x10 = BitVec.ofInt 64 (-1) := by
      rw [hx10_q9, ite_eq_left_iff.mpr (fun h => (h hlt).elim)]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 2267) (target := 2268) (by omega) hpcq9 dec_2267
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_neg, getReg_x0, bv64_blt_neg1_zero, hpcq9, pc_add4]; rfl)
    have hsw_strict := hlov.1 hlt
    have hsw : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) := by
      have hpos := inv.hpos (i-1) (by omega)
      have hle : ((FP_DELTA_NUM : ℚ) / (FP_DELTA_DEN : ℚ) + 1 / 1000) * gsSqQ B (i - 1) (by omega) ≤
          ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) :=
        mul_le_mul_of_nonneg_right p.hd_swap_ge hpos.le
      exact lt_of_lt_of_le hsw_strict hle
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyRectLov; omega) (by unfold cyRectLov; omega),
      RectRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_s.trans (MemExcept.of_mem_eq hmf _),
      by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_rectLovPostCholMod_rAddr lay), hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_rectLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inl ⟨hpcf, hsw⟩⟩
  · -- Pass branch: x10 = 0 or 1, BGE taken -> pc = 1288 (fl_pass)
    have hge : (FP_DELTA_NUM : Int) * D (i - 1) ≤ (FP_DELTA_DEN : Int) * (R_i + mu2_d) := le_of_not_gt hlt
    have hslt_false : (q9.getReg .x10).slt 0#64 = false := by
      rw [hx10_q9, ite_eq_right_iff.mpr (fun h => (hlt h).elim)]
      split_ifs <;> decide
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 2267) (target := 2302) (by omega) hpcq9 dec_2267
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [getReg_x0, hslt_false, hpcq9]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (q9.setPC) (pc_branch_fwd (idx := 2267) (off := 140) (target := 2302) (by decide) (by omega)))
    have hpass := hlov.2 hge
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyRectLov; omega) (by unfold cyRectLov; omega),
      RectRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_s.trans (MemExcept.of_mem_eq hmf _),
      by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_rectLovPostCholMod_rAddr lay), hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_rectLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inr ⟨hpcf, hpass.1, hpass.2, fun t ht => (hfit.2.2.2.2.2.1 t ht).2⟩⟩


#print axioms run_fl_rect_lovasz
end HermiteSVP.Gen
