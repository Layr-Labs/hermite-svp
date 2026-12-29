import Submission.BKZRectPreZero
import Submission.BKZCompressedPrefix
import Submission.BKZDepSwapGSO
import Submission.BKZWideParams
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

/-- For the particular beta-19 arithmetic parameters the actual
Lovasz test, pass and swap are composed into a complete nonzero-row
iteration tail. No full-rank hypothesis on the padded matrix is used. -/
theorem run_rect_nonzero_tail {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL)
    (B : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv B MU D i FP_P fpParamsBKZ.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ B r hr ≤ fpParamsBKZ.S1^2)
    (hgs : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0)
    (hmu : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501/1000)
    (hpad : padRows (fun (r : Fin (k+1)) (c : Fin k) => B r c.castSucc) = B)
    (hpos : 1 ≤ rowSqQ B i hi)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2177))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 1)
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc)
    (hD : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ (sf : State) (C : Fin (k+1) → Fin (k+1) → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int) (j : Nat),
      GuardedRunsLe regions s sf (cyRectLov k + cySwap k + cyPass k) (cyRectLov k + cySwap k + cyPass k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1997) ∧ RectRegs lay sf ∧
      MemExcept s sf (fun a => RectLovMod lay a ∨ RectLLPLoopMod lay a) ∧
      SameRowLat C B ∧ DepCholeskyInv C MU' D' j FP_P fpParamsBKZ.alpha ∧
      (∀ r (hr : r < k+1), rowSqQ C r hr ≤ fpParamsBKZ.S1^2) ∧
      (∀ r (hr : r < k+1), gsSqQ C r hr ≤ fpParamsBKZ.M_sq_0) ∧
      rdW sf (lay.sb+64) = BitVec.ofNat 64 j ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = C ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc) ∧
      (∀ a < j, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < j → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU' a b) ∧
      ((j = i+1 ∧ C = B) ∨ (j = (if i=1 then 1 else i-1) ∧ 1000*depPhi C ≤ 999*depPhi B ∧ C = rowSwap B ⟨i-1,by omega⟩ ⟨i,hi⟩)) ∧ (∀ t, compressedPrefix C t ≤ compressedPrefix B t) ∧
      (∀ t, t ≤ k+1 → bD (gramMat C) t ≤ bD (gramMat B) t) := by
  have hsb := lay.sb_lt_pow64
  have htone_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  obtain ⟨s1,r1,hreg1,hmem1,hR,hMUr,hbranch⟩ := run_fl_rect_lovasz lay fpParamsBKZ B MU D hi1 hi inv hrows hmu hpad hpc hx5 hregs h64 hB hD hMU
  have h64_1 : rdW s1 (lay.sb+64) = BitVec.ofNat 64 i := by
    rw [hmem1 _ (by omega) (not_rectLovMod_hdr lay (Or.inr (Or.inl rfl))),h64]
  have htone1 : getS s1 (lay.slot 20) FP_L_W = 1 := by
    rw [hmem1.getS_eq htone_ok.lt_pow64 (fun t ht => not_rectLovMod_tone lay ht),htone]
  have hB1 : ∀ r c (hr : r < k+1) (hc : c < k), getS s1 (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc := by
    intro r c hr hc
    rw [hmem1.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_rectLovMod_bAddr lay hr hc ht),hB r c hr hc]
  have hD1 : ∀ a < i, getS s1 (lay.dAddr a) FP_L_W = D a := by
    intro a ha
    rw [hmem1.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_rectLovMod_dAddr lay (by omega) ht),hD a ha]
  have hMU1 : ∀ a b, a < i → b < a → getS s1 (lay.muAddr a b) FP_L_MU = MU a b := by
    intro a b ha hb
    rw [hmem1.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_rectLovMod_muAddr lay),hMU a b ha hb]
  rcases hbranch with ⟨hpc1,hsw⟩ | ⟨hpc1,hlov,hRerr,hMUerr⟩
  · have hsw' : gsSqQ B i hi + (gsMuQ B i (i-1) hi (by omega))^2 * gsSqQ B (i-1) (by omega) <
        (999/1000 : ℚ)*gsSqQ B (i-1) (by omega) := by
      simpa [fpParamsBKZ,fpParams32,FP_DELTA_NUM,FP_DELTA_DEN] using hsw
    have hz : ∀ r, B r (Fin.last k) = 0 := by
      intro r
      rw [← hpad]
      simp [padRows]
    obtain ⟨sf,D',rf,hpcf,hregf,hmemf,hj1,hjk,h64f,htonef,hlat,hinvf,hrowsf,hphif,hBf,hDf,hMUf⟩ :=
      run_fl_rect_swap lay fpParamsBKZ B MU D hi1 hi inv hrows hz (fun _ => hpos) hsw' hpc1 hreg1 h64_1 htone1 hB1 hD1 hMU1
    let C := rowSwap B ⟨i-1,by omega⟩ ⟨i,hi⟩
    have hgsf : ∀ t (ht : t < k+1), gsSqQ C t ht ≤ fpParamsBKZ.M_sq_0 := by
      intro t ht
      exact (dep_swap_gso_all B hi1 hi inv.hpos hsw' t ht).trans (max_le (hgs (i-1) (by omega)) (hgs t ht))
    exact ⟨sf,C,MU,D',_,(r1.thenDo rf).mono (by omega) (by omega),hpcf,hregf,
      (hmem1.mono fun _ h => Or.inl h).trans (hmemf.mono fun _ h => Or.inr h),hlat,hinvf,hrowsf,hgsf,h64f,htonef,hBf,hDf,hMUf,Or.inr ⟨rfl,hphif,rfl⟩,compressedPrefix_swap_le B hi1 hi inv.hpos hsw',dep_swap_prefix_det_le B hi1 hi inv.hpos hsw'⟩
  · let R := fpCholR B MU D i FP_P hi i
    let M := fpCholMU B MU D i FP_P hi
    obtain ⟨sf,rf,hpcf,hregf,hmemf,h64f,htonef,hinvf,hBf,hDf,hMUf⟩ :=
      run_fl_rect_pass lay fpParamsBKZ B MU D R M hi1 hi inv hmu hlov hRerr hMUerr hpc1 hreg1 h64_1 htone1 hB1 hD1 hMU1 hR hMUr
    exact ⟨sf,B,_,_,i+1,(r1.thenDo rf).mono (by omega) (by omega),hpcf,hregf,
      (hmem1.mono fun _ h => Or.inl h).trans (hmemf.mono fun _ h => Or.inr h),sameRowLat_refl B,hinvf,hrows,hgs,h64f,htonef,hBf,hDf,hMUf,Or.inl ⟨rfl,rfl⟩,fun _ => le_rfl,fun _ _ => le_rfl⟩

#print axioms run_rect_nonzero_tail
end HermiteSVP.Gen
