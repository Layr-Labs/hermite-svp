import Submission.BKZRectModeZero
import Submission.BKZRectSwap
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

def RectPreZeroMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (i a : Nat) : Prop :=
  RectLovMod lay a ∨ (a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) ∨
    RectSRMod lay a ∨ (a = lay.sb + 232 ∨ InRange a (lay.bBase+i*lay.bStride) (lay.bBase+(i+1)*lay.bStride))

theorem run_rect_pre_zero {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B0 : Fin (k+1) → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv (padRows B0) MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B0) r hr ≤ p.S1^2)
    (hgs_le : ∀ r (hr : r < k+1), gsSqQ (padRows B0) r hr ≤ p.M_sq_0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4*1999))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r,hr⟩ ⟨c,hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ (sf : State) (B1 : Fin (k+1) → Fin (k+1) → Int),
      GuardedRunsLe regions s sf (cyRectChol k + 3 + cyFPLdtmp k + cyFPSR k + cyFPSttmp k)
        (cyRectChol k + 3 + cyFPLdtmp k + cyFPSR k + cyFPSttmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2176) ∧ RectRegs lay sf ∧
      MemExcept s sf (RectPreZeroMod lay i) ∧ SameRowLat B1 (padRows B0) ∧
      DepCholeskyInv B1 MU D i FP_P p.alpha ∧
      (∀ r (hr : r < k+1), gsSqQ B1 r hr = gsSqQ (padRows B0) r hr) ∧
      depPhi B1 = depPhi (padRows B0) ∧
      (∀ m ≤ k+1, bD (gramMat B1) m = bD (gramMat (padRows B0)) m) ∧
      (∀ n, SameRowLat (cutRows B1 n) (cutRows (padRows B0) n)) ∧
      (∀ r (hr : r < k+1), rowSqQ B1 r hr ≤ p.S1^2) ∧
      (∀ l (hl : l < i), |gsMuQ B1 i l hi (by omega)| ≤ 501/1000) ∧
      rdW sf (lay.sb+64) = BitVec.ofNat 64 i ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B1 ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc) ∧
      (∀ a < i, getS sf (lay.dAddr a) FP_L_W = D a) ∧
      (∀ a b, a < i → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU a b) ∧
      (∀ r (hr : r < k+1), i < r → B1 ⟨r,hr⟩ = (padRows B0) ⟨r,hr⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkRows
  obtain ⟨s6,r6,hpc6,hregs6,hmem6_s,hMUr6⟩ := run_rect_mode_zero lay p B0 MU D hi inv hrows hpc hregs h64 hB_mem hD_mem hMU_mem
  have hfit0 := p.dep_chol_unred_fits hkN hi inv hrows
  -- fl_ldtmp (988..1007 -> 1008)
  obtain ⟨s7, r7, hpc7, hregs7, hmem7, hbtmp7⟩ := run_fl_rect_ldtmp lay p B0 hi hpc6 hregs6
    (by rw [hmem6_s (lay.sb + 64) (by omega) (not_rectLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
    (fun r c hr hc => by rw [hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_rectLovMod_bAddr lay hr hc ht)]; exact hB_mem r c hr hc)
  -- fl_sr (1008..1141 -> 1142)
  obtain ⟨s8, B1, r8, hpc8, hregs8, hmem8, hlat1, hdet1, hpref1, htail1, hbD1, hgs1_eq, hcut1, hred1, hbtmp8⟩ :=
    run_fl_rect_sr lay p (padRows B0) MU D (fpCholMU (padRows B0) MU D i FP_P hi) hi1 hi inv hrows
      (fun l hl => (hfit0.2.2.2.2.2 l hl).2) hpc7 hregs7
      (by rw [hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
              hmem6_s (lay.sb + 64) (by omega) (not_rectLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
      (by rw [hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, RectLayout.slot, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
              hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_rectLovMod_tone lay ht), htone])
      (fun r c hr hc => by
        rw [hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
          rcases h with h|h
          · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
          · have hrc : r * k + c + 1 ≤ (k+1) * k := by
              have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
              omega
            have h1 : (r * k + c) * FP_L_B + t < (k+1) * k * FP_L_B := by
              have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
            have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
              have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                simp only [RectLayout.bAddr, RectLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
                simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
              omega
            simp only [InRange] at h; omega),
          hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_rectLovMod_bAddr lay hr hc ht)]
        simpa [padRows,hc] using hB_mem r c hr hc)
      (fun a b ha hb => by
        rw [hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [InRange, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
            hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_rectLovMod_muAddr lay)]
        exact hMU_mem a b ha hb)
      (fun t ht => by simpa [padRows,ht] using hbtmp7 t ht)
      (fun t ht => by
        rw [hmem7.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]
        exact hMUr6 t ht)
  have hinv1 : DepCholeskyInv B1 MU D i FP_P p.alpha :=
    depCholeskyInv_of_prefix_eq inv le_rfl hpref1
  have hgs1_le : ∀ r (hr : r < k+1), gsSqQ B1 r hr ≤ p.M_sq_0 := fun r hr => (hgs1_eq r hr).le.trans (hgs_le r hr)
  have hphi1_eq : depPhi B1 = depPhi (padRows B0) := by
    unfold depPhi; apply Finset.prod_congr rfl; intro m hm
    rw [hbD1 m (by have := Finset.mem_Icc.mp hm; omega)]
  have hrows1 : ∀ r (hr : r < k+1), rowSqQ B1 r hr ≤ p.S1 ^ 2 := by
    intro r hr
    by_cases hri : r = i
    · subst hri
      have h1 := dep_rowSqQ_reduced_le B1 hr p.hM_pos.le (fun l hl => hinv1.hpos l hl) hgs1_le hred1
      have h2 : (1 + (r : ℚ)) * p.M_sq_0 ≤ (1 + (FP_N : ℚ)) * p.M_sq_0 :=
        mul_le_mul_of_nonneg_right (by have : (r : ℚ) ≤ (FP_N : ℚ) := Nat.cast_le.mpr (by omega); linarith) p.hM_pos.le
      exact (h1.trans h2).trans p.hM_S1
    · unfold rowSqQ gramMat; simp only [Matrix.of_apply]
      have hrow_eq : B1 ⟨r, hr⟩ = (padRows B0) ⟨r, hr⟩ := by
        by_cases hlt : r < i
        · exact hpref1 r hlt
        · exact htail1 r (by omega) hr
      have hsum_eq : ∑ c : Fin (k+1), B1 ⟨r, hr⟩ c * B1 ⟨r, hr⟩ c = ∑ c : Fin (k+1), (padRows B0) ⟨r, hr⟩ c * (padRows B0) ⟨r, hr⟩ c :=
        Finset.sum_congr rfl fun c _ => by rw [congrFun hrow_eq c]
      rw [hsum_eq]; exact hrows r hr
  have hB1_fit_B : ∀ c : Fin (k+1), -(2 ^ (64 * FP_L_B - 1) : Int) ≤ B1 ⟨i, hi⟩ c ∧ B1 ⟨i, hi⟩ c < 2 ^ (64 * FP_L_B - 1) := by
    intro c
    have h1 := p.entry_abs_le hrows1 ⟨i, hi⟩ c
    have h2 : |B1 ⟨i, hi⟩ c| < 2 ^ (64 * FP_L_B - 1) := lt_of_le_of_lt h1 p.hS1_fit_B
    exact ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2⟩
  -- fl_sttmp (1142..1161 -> 1162)
  obtain ⟨s9, r9, hpc9, hregs9, hmem9, hBi9⟩ := run_fl_rect_sttmp lay p (fun c : Fin k => B1 ⟨i, hi⟩ c.castSucc) hi (fun c => hB1_fit_B c.castSucc) hpc8 hregs8
    (by rw [hmem8 (lay.sb + 64) (by omega) (not_rectSRMod_hdr lay (Or.inr (Or.inl rfl))),
            hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
            hmem6_s (lay.sb + 64) (by omega) (not_rectLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
    hbtmp8
  have hB1_mem9 : ∀ r c (hr : r < k+1) (hc : c < k), getS s9 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc := by
    intro r c hr hc
    by_cases hri : r = i
    · subst hri; exact hBi9 c hc
    · have hne_row : ∀ t < FP_L_B, ¬(lay.bAddr r c + 8 * t = lay.sb + 232 ∨
          InRange (lay.bAddr r c + 8 * t) (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) := by
        intro t ht h
        rcases h with h | h
        · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
        · simp only [InRange, RectLayout.bAddr] at h
          by_cases hlt : r < i
          · have h1 : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, one_mul] at h1
            have h2 : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
              have h3 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
              have h4 : lay.bStride = k * (8 * FP_L_B) := by simp only [RectLayout.bStride]; ring
              rw [Nat.add_mul, one_mul] at h3; omega
            omega
          · have h1 : (i + 1) * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
            omega
      rw [hmem9.getS_eq (lay.bAddr_ok hr hc).lt_pow64 hne_row,
          hmem8.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_rectSRMod_bAddr lay hr hc ht),
          hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
            rcases h with h|h
            · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
            · have hrc : r * k + c + 1 ≤ (k+1) * k := by
                have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                omega
              have h1 : (r * k + c) * FP_L_B + t < (k+1) * k * FP_L_B := by
                have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
              have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
                have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                  simp only [RectLayout.bAddr, RectLayout.bStride]; ring
                have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
                  simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
                omega
              simp only [InRange] at h; omega),
          hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_rectLovMod_bAddr lay hr hc ht),
          hB_mem r c hr hc]
      have hrow_eq : B1 ⟨r, hr⟩ = (padRows B0) ⟨r, hr⟩ := by
        by_cases hlt : r < i; · exact hpref1 r hlt
        · exact htail1 r (by omega) hr
      simpa [padRows,hc] using (congrFun hrow_eq (⟨c, hc⟩ : Fin k).castSucc).symm
  have h64_9 : rdW s9 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem9 (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.bBase, RectLayout.tb]; omega),
        hmem8 (lay.sb + 64) (by omega) (not_rectSRMod_hdr lay (Or.inr (Or.inl rfl))),
        hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        hmem6_s (lay.sb + 64) (by omega) (not_rectLovMod_hdr lay (Or.inr (Or.inl rfl))), h64]
  have htone_9 : getS s9 (lay.slot 20) FP_L_W = 1 := by
    rw [hmem9.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, RectLayout.slot, RectLayout.bBase, RectLayout.tb]; omega),
        hmem8.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_rectSRMod_tone lay ht),
        hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, RectLayout.slot, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_rectLovMod_tone lay ht), htone]
  have hD_mem9 : ∀ a < i, getS s9 (lay.dAddr a) FP_L_W = D a := fun a ha => by
    have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.dAddr a := by
      have h1 : (i + 1) * lay.bStride ≤ (k+1) * lay.bStride := Nat.mul_le_mul_right _ hi
      simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase]; omega
    rw [hmem9.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
          rcases h with h|h
          · simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [InRange] at h; omega),
        hmem8.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_rectSRMod_dAddr lay (by omega) ht),
        hmem7.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
          rcases h with h|h
          · simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [InRange, RectLayout.dAddr] at h; omega),
        hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_rectLovMod_dAddr lay (by omega) ht),
        hD_mem a ha]
  have hMU_mem9 : ∀ a b, a < i → b < a → getS s9 (lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
    have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.muAddr a b := by
      have h1 : (i + 1) * lay.bStride ≤ (k+1) * lay.bStride := Nat.mul_le_mul_right _ hi
      simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase]; omega
    rw [hmem9.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ h => by
          rcases h with h|h
          · simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [InRange] at h; omega),
        hmem8.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_rectSRMod_muAddr lay),
        hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ h => by
          rcases h with h|h
          · simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [InRange, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase] at h; omega),
        hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_rectLovMod_muAddr lay),
        hMU_mem a b ha hb]
  have hmod : MemExcept s s9 (RectPreZeroMod lay i) :=
    (((hmem6_s.mono fun _ h => Or.inl h).trans (hmem7.mono fun _ h => Or.inr (Or.inl h))).trans
      (hmem8.mono fun _ h => Or.inr (Or.inr (Or.inl h)))).trans (hmem9.mono fun _ h => Or.inr (Or.inr (Or.inr h)))
  exact ⟨s9,B1,((r6.thenDo r7).thenDo r8).thenDo r9,hpc9,hregs9,hmod,hlat1,hinv1,hgs1_eq,hphi1_eq,hbD1,hcut1,hrows1,hred1,h64_9,htone_9,hB1_mem9,hD_mem9,hMU_mem9,fun r hr hi => htail1 r hi hr⟩
#print axioms run_rect_pre_zero
end HermiteSVP.Gen
