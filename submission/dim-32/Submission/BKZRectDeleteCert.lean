import Submission.BKZRectDelete
import Submission.BKZRectSwap
import Submission.BKZDepDeleteGSO
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

/-- Deletion with the stale final duplicate retained preserves the
integer row lattice, not just the real span. -/
theorem depDelete_sameRowLat {k : Nat} (B : Fin k → Fin k → Int) {i : Nat}
    (hi : i < k) (hz : B ⟨i,hi⟩ = 0) : SameRowLat (depDeleteRow B i) B := by
  constructor
  · intro j
    by_cases hji : j.val = i
    · have he : j = ⟨i,hi⟩ := Fin.ext hji
      refine ⟨fun _ => 0, fun r => ?_⟩
      simp [he,hz]
    · by_cases hjlt : j.val < i
      · refine ⟨fun t => if t=j then 1 else 0, fun r => ?_⟩
        have hno : ¬(i ≤ j.val ∧ j.val+1 < k) := by omega
        simp [depDeleteRow,hno]
      · let j' : Fin k := ⟨j.val-1,by omega⟩
        have hyes : i ≤ j'.val ∧ j'.val+1 < k := by dsimp [j']; omega
        have he : (⟨j'.val+1,hyes.2⟩ : Fin k) = j := by apply Fin.ext; dsimp [j']; omega
        refine ⟨fun t => if t=j' then 1 else 0, fun r => ?_⟩
        simp [depDeleteRow,hyes,he]
  · intro j
    by_cases hj : i ≤ j.val ∧ j.val+1 < k
    · refine ⟨fun t => if t=⟨j.val+1,hj.2⟩ then 1 else 0, fun r => ?_⟩
      simp [depDeleteRow,hj]
    · refine ⟨fun t => if t=j then 1 else 0, fun r => ?_⟩
      simp [depDeleteRow,hj]

theorem getS_single_zero_iff (s : State) (a : Nat) :
    getS s a FP_L_B = 0 ↔ rdW s a = 0#64 := by
  have hh : getU s a FP_L_B = (rdW s a).toNat := by norm_num [FP_L_B,getU]
  unfold getS
  rw [hh]
  have hlt := (rdW s a).isLt
  norm_num [FP_L_B] at hlt ⊢
  constructor
  · intro h
    split at h <;> rename_i hh'
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · omega
  · intro h
    simp [h]

/-- At the zero-scan branch, translate the actual word copies to the
padded mathematical matrix and preserve its dependent prefix invariant. -/
theorem run_rect_delete_cert {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i n : Nat} (hi : i < n) (hn : n ≤ k+1) (hlim : lay.btmpBase < 2^63)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ B r hr ≤ p.S1^2)
    (hgs : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ p.M_sq_0)
    (hzero : ∀ r, B r (Fin.last k) = 0)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2344))
    (hregs : RectRegs lay s)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) (hmreg : lay.ctrl4 = BitVec.ofNat 64 (k+1))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (lay.bBase+i*lay.bStride))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (lay.bBase+(i+1)*lay.bStride))
    (hz : ∀ j < k, rdW s (lay.bBase+i*lay.bStride+8*j) = 0#64)
    (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc)
    (hD : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    let C := depDeleteRow B i
    let lay' : RectLayout regions k inL outL := {lay with ctrl3 := BitVec.ofNat 64 (n-1), ctrl4 := BitVec.ofNat 64 k}
    ∃ sf : State, GuardedRunsLe regions s sf (6*((k-i)*k)+7) (6*((k-i)*k)+7) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1997) ∧ RectRegs lay' sf ∧
      MemOnlyIn s sf (lay.bBase+i*lay.bStride) (lay.bBase+k*lay.bStride) ∧
      SameRowLat C B ∧ DepCholeskyInv C MU D i FP_P p.alpha ∧
      (∀ r (hr : r < k+1), rowSqQ C r hr ≤ p.S1^2) ∧
      (∀ r (hr : r < k+1), gsSqQ C r hr ≤ p.M_sq_0) ∧
      rdW sf (lay.sb+64) = BitVec.ofNat 64 i ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = C ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc) ∧
      (∀ a < i, getS sf (lay.dAddr a) FP_L_W = D a) ∧
      (∀ a b, a < i → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU a b) := by
  intro C lay'
  have hsb := lay.sb_lt_pow64
  have hik : i < k+1 := by omega
  have hstride : lay.bStride = 8*k := by simp [RectLayout.bStride,FP_L_B]
  have hzrow : B ⟨i,hik⟩ = 0 := by
    funext c
    refine Fin.lastCases ?_ (fun j => ?_) c
    · exact hzero _
    · have h := hz j.val j.isLt
      have hh : lay.bAddr i j.val = lay.bBase+i*lay.bStride+8*j.val := by simp [RectLayout.bAddr,FP_L_B]; ring
      rw [← hh] at h
      rw [← hB i j.val hik j.isLt]
      exact (getS_single_zero_iff s _).2 h
  obtain ⟨sf,rf,hpcf,hregf,hmemf,hcopy⟩ := run_rect_delete_rows lay hi hn (show k+1 ≤ k+1 from le_rfl) hlim hpc hregs hnreg hmreg h6 h7
  have hcnt : k+1-(i+1) = k-i := by omega
  rw [hcnt] at rf hmemf hcopy
  have hend : lay.bBase+i*lay.bStride+8*((k-i)*k) = lay.bBase+k*lay.bStride := by
    rw [hstride]
    have h : i+(k-i) = k := by omega
    calc lay.bBase+i*(8*k)+8*((k-i)*k) = lay.bBase+(i+(k-i))*(8*k) := by ring
      _ = _ := by rw [h]
  rw [hend] at hmemf
  have hlat : SameRowLat C B := depDelete_sameRowLat B hik hzrow
  have hpref : ∀ a (ha : a < i), C ⟨a,by omega⟩ = B ⟨a,by omega⟩ := by
    intro a ha
    have hh : ¬(i ≤ a ∧ a+1 < k+1) := by omega
    simp only [C,depDeleteRow,Fin.val_mk,dif_neg hh]
  have hinv := depCholeskyInv_of_prefix_eq inv le_rfl hpref
  have hrows' : ∀ r (hr : r < k+1), rowSqQ C r hr ≤ p.S1^2 := by
    intro r hr
    by_cases hh : i ≤ r ∧ r+1 < k+1
    · simpa only [C,depDeleteRow,rowSqQ,gramMat,Matrix.of_apply,dif_pos hh] using hrows (r+1) hh.2
    · simpa only [C,depDeleteRow,rowSqQ,gramMat,Matrix.of_apply,dif_neg hh] using hrows r hr
  have hgs' : ∀ r (hr : r < k+1), gsSqQ C r hr ≤ p.M_sq_0 := by
    intro r hr
    by_cases hh : r+1 < k+1
    · rw [show gsSqQ C r hr = _ from depDelete_gso B hik hzrow hh]
      exact hgs _ (by split <;> omega)
    · have he : r = k := by omega
      subst r
      have hh := depDelete_last_zero B hik hzrow
      simpa [C] using hh.le.trans p.hM_pos.le
  have hBf : ∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = C ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc := by
    intro r c hr hc
    by_cases hh : i ≤ r ∧ r+1 < k+1
    · have hidx : (r-i)*k+c < (k-i)*k := by
        have h1 : (r-i+1)*k ≤ (k-i)*k := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,one_mul] at h1; omega
      have ha : lay.bBase+i*lay.bStride+8*((r-i)*k+c) = lay.bAddr r c := by
        simp only [RectLayout.bAddr,hstride,FP_L_B]
        have he : i+(r-i) = r := by omega
        calc lay.bBase+i*(8*k)+8*((r-i)*k+c) = lay.bBase+(i+(r-i))*(8*k)+c*8 := by ring
          _ = _ := by rw [he]
      have hb : lay.bBase+(i+1)*lay.bStride+8*((r-i)*k+c) = lay.bAddr (r+1) c := by
        simp only [RectLayout.bAddr,hstride,FP_L_B]
        have he : i+1+(r-i) = r+1 := by omega
        calc lay.bBase+(i+1)*(8*k)+8*((r-i)*k+c) = lay.bBase+(i+1+(r-i))*(8*k)+c*8 := by ring
          _ = _ := by rw [he]
      have h := hcopy _ hidx
      rw [ha,hb] at h
      simp only [getS, getU,FP_L_B,Finset.sum_range_one,mul_zero,pow_zero,mul_one,add_zero] at hB ⊢
      rw [h]
      simpa only [C,depDeleteRow,dif_pos hh,Fin.val_mk] using hB (r+1) c hh.2 hc
    · have hd : lay.bAddr r c+8*FP_L_B ≤ lay.bBase+i*lay.bStride ∨ lay.bBase+k*lay.bStride ≤ lay.bAddr r c := by
        by_cases hrlt : r < i
        · left
          have he := Nat.mul_le_mul_right lay.bStride (show r+1 ≤ i by omega)
          rw [Nat.add_mul,one_mul] at he
          simp only [RectLayout.bAddr,hstride,FP_L_B] at he ⊢; omega
        · right
          have he : r = k := by omega
          simp [he,RectLayout.bAddr]
      rw [hmemf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 hd,hB r c hr hc]
      simp only [C,depDeleteRow,Fin.val_mk,dif_neg hh]
  have h64f : rdW sf (lay.sb+64) = BitVec.ofNat 64 i := by
    rw [hmemf.rdW_eq (by omega) (Or.inl (by simp only [RectLayout.bBase,RectLayout.tb]; omega)),h64]
  have htonef : getS sf (lay.slot 20) FP_L_W = 1 := by
    have hh : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
    rw [hmemf.getS_eq hh.lt_pow64 (Or.inl (by simp only [RectLayout.slot,RectLayout.bBase]; omega)),htone]
  have hDf : ∀ a < i, getS sf (lay.dAddr a) FP_L_W = D a := by
    intro a ha
    rw [hmemf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (Or.inr (by simp only [RectLayout.dAddr,RectLayout.dBase,RectLayout.btmpBase,Nat.add_mul,one_mul]; omega)),hD a ha]
  have hMUf : ∀ a b, a < i → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU a b := by
    intro a b ha hb
    rw [hmemf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (Or.inr (by simp only [RectLayout.muAddr,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase,RectLayout.btmpBase,Nat.add_mul,one_mul]; omega)),hMU a b ha hb]
  have hregf' : RectRegs lay' sf := by
    simpa [lay'] using hregf
  exact ⟨sf,rf,hpcf,hregf',hmemf,hlat,hinv,hrows',hgs',h64f,htonef,hBf,hDf,hMUf⟩

#print axioms depDelete_sameRowLat
#print axioms run_rect_delete_cert
end HermiteSVP.Gen
