import Submission.BKZRectNonzeroTail
import Submission.BKZRectDeleteCert
import Submission.BKZRectGuard
import Submission.BKZDepRankInvariant
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

def cyRectIteration (k : Nat) : Nat :=
  2 + cyRectChol k + 3 + cyFPLdtmp k + cyFPSR k + cyFPSttmp k +
    (4*k+10) + cyRectLov k + cySwap k + cyPass k + 6*k*k+7

def RectIterationMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (i a : Nat) : Prop :=
  RectPreZeroMod lay i a ∨ RectLovMod lay a ∨ RectLLPLoopMod lay a ∨ InRange a lay.bBase lay.btmpBase

/-- Entire pre-deletion cloned LLL iteration: guard, size reduction,
zero scan, and either physical deletion, Lovasz pass or adjacent swap.
The output records which case occurred, so the subsequent loop proof
can charge it to the correct termination measure. -/
theorem run_rect_iteration_before_delete {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL)
    (B0 : Fin (k+1) → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i n : Nat} (hi1 : 1 ≤ i) (hi : i < n) (hn : n ≤ k+1)
    (hlim : lay.btmpBase < 2^63)
    (inv : DepCholeskyInv (padRows B0) MU D i FP_P fpParamsBKZ.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B0) r hr ≤ fpParamsBKZ.S1^2)
    (hgs : ∀ r (hr : r < k+1), gsSqQ (padRows B0) r hr ≤ fpParamsBKZ.M_sq_0)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1997))
    (hregs : RectRegs lay s)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) (hmreg : lay.ctrl4 = BitVec.ofNat 64 (k+1))
    (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r,hr⟩ ⟨c,hc⟩)
    (hD : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ (sf : State) (C : Fin (k+1) → Fin (k+1) → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int)
       (j : Nat) (deleted : Bool),
      let lay' : RectLayout regions k inL outL := if deleted then {lay with ctrl3 := BitVec.ofNat 64 (n-1), ctrl4 := BitVec.ofNat 64 k} else lay
      GuardedRunsLe regions s sf (cyRectIteration k) (cyRectIteration k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1997) ∧ RectRegs lay' sf ∧
      MemExcept s sf (RectIterationMod lay i) ∧
      SameRowLat C (padRows B0) ∧ DepCholeskyInv C MU' D' j FP_P fpParamsBKZ.alpha ∧
      (∀ r (hr : r < k+1), rowSqQ C r hr ≤ fpParamsBKZ.S1^2) ∧
      (∀ r (hr : r < k+1), gsSqQ C r hr ≤ fpParamsBKZ.M_sq_0) ∧
      rdW sf (lay.sb+64) = BitVec.ofNat 64 j ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = C ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc) ∧
      (∀ a < j, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < j → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU' a b) ∧
      (if deleted then j=i ∧ gsSqQ C k (by omega) = 0 ∧ SameRowLat (cutRows C k) (padRows B0) ∧
        (∀ t (ht : t < k), n-1 ≤ t → gsSqQ C t (by omega) = gsSqQ (padRows B0) (t+1) (by omega)) ∧
        (∀ t (ht : t < k), n-1 ≤ t → C ⟨t,by omega⟩ = (padRows B0) ⟨t+1,by omega⟩)
        else bD (gramMat C) n = bD (gramMat (padRows B0)) n ∧
        (∀ t (ht : t < k+1), n ≤ t → gsSqQ C t ht = gsSqQ (padRows B0) t ht) ∧
        (∀ t (ht : t < k+1), n ≤ t → C ⟨t,ht⟩ = (padRows B0) ⟨t,ht⟩) ∧
        ((j=i+1 ∧ depPhi C = depPhi (padRows B0)) ∨
        (j=(if i=1 then 1 else i-1) ∧ 1000*depPhi C ≤ 999*depPhi (padRows B0)))) ∧
      (∀ t, compressedPrefix C t ≤ compressedPrefix (padRows B0) t) ∧
      (∀ t, t ≤ k → bD (gramMat (padRows B0)) (t+1) = 0 →
        if deleted then SameRowLat (cutRows C t) (cutRows (padRows B0) (t+1))
        else SameRowLat (cutRows C (t+1)) (cutRows (padRows B0) (t+1)) ∧ bD (gramMat C) (t+1) = 0) := by
  have hkN := lay.hkRows
  have hN := fpParamsBKZ.hN_lt
  obtain ⟨s1,r1,hpc1,hreg1,hm1⟩ := run_rect_lll_guard lay (show n < 2^63 by omega) (show i ≤ n by omega) hpc hregs h64 hnreg
  have hpc1' : s1.pc = BitVec.ofNat 64 (4096+4*1999) := by simpa [show i ≠ n by omega] using hpc1
  obtain ⟨s2,B1,r2,hpc2,hreg2,hmem2,hlat,hinv,hgseq,hphi,hbD1,hcut1,hrows2,hmu,h64_2,htone2,hB2,hD2,hMU2,hTail⟩ :=
    run_rect_pre_zero lay fpParamsBKZ B0 MU D hi1 (by omega) inv hrows hgs hpc1' hreg1
      (by rwa [rdW_of_mem_eq hm1]) (by rwa [getS_of_mem_eq hm1])
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun a ha => by rw [getS_of_mem_eq hm1]; exact hD a ha)
      (fun a b ha hb => by rw [getS_of_mem_eq hm1]; exact hMU a b ha hb)
  have hpad : padRows (fun (r : Fin (k+1)) (c : Fin k) => B1 r c.castSucc) = B1 :=
    padRows_of_sameRowLat _ _ (by intro r; simp [padRows]) hlat
  have hz : ∀ r, B1 r (Fin.last k) = 0 := by
    intro r; rw [← hpad]; simp [padRows]
  have hgs2 : ∀ r (hr : r < k+1), gsSqQ B1 r hr ≤ fpParamsBKZ.M_sq_0 := fun r hr => (hgseq r hr).le.trans (hgs r hr)
  obtain ⟨s3,r3,hreg3,hm3,hbranch⟩ := run_rect_zero_check lay (by omega) hlim hpc2 hreg2 h64_2
  have h64_3 : rdW s3 (lay.sb+64) = BitVec.ofNat 64 i := by rwa [rdW_of_mem_eq hm3]
  have htone3 : getS s3 (lay.slot 20) FP_L_W = 1 := by rwa [getS_of_mem_eq hm3]
  have hB3 := fun r c hr hc => (getS_of_mem_eq hm3 (lay.bAddr r c) FP_L_B).trans (hB2 r c hr hc)
  have hD3 := fun a ha => (getS_of_mem_eq hm3 (lay.dAddr a) FP_L_W).trans (hD2 a ha)
  have hMU3 := fun a b ha hb => (getS_of_mem_eq hm3 (lay.muAddr a b) FP_L_MU).trans (hMU2 a b ha hb)
  have hmem3 : MemExcept s s3 (RectIterationMod lay i) :=
    ((MemExcept.of_mem_eq hm1 _).trans (hmem2.mono fun _ h => Or.inl h)).trans (MemExcept.of_mem_eq hm3 _)
  have rpre := (r1.thenDo r2).thenDo r3
  rcases hbranch with ⟨hpc3,h6,h7,hzero⟩ | ⟨hpc3,hx5,hw⟩
  · have hzero3 : ∀ j < k, rdW s3 (lay.bBase+i*lay.bStride+8*j) = 0#64 := by
      intro j hj; rw [rdW_of_mem_eq hm3]; exact hzero j hj
    have hzrow : B1 ⟨i,by omega⟩ = 0 := by
      funext c
      refine Fin.lastCases ?_ (fun j => ?_) c
      · exact hz _
      · have hh : lay.bAddr i j.val = lay.bBase+i*lay.bStride+8*j.val := by simp [RectLayout.bAddr,FP_L_B]; ring
        rw [← hB3 i j.val (by omega) j.isLt]
        exact (getS_single_zero_iff s3 _).2 (by rw [hh]; exact hzero3 j.val j.isLt)
    obtain ⟨sf,rf,hpcf,hregf,hmemf,hlatf,hinvf,hrowsf,hgsf,h64f,htonef,hBf,hDf,hMUf⟩ :=
      run_rect_delete_cert lay fpParamsBKZ B1 MU D hi hn hlim hinv hrows2 hgs2 hz hpc3 hreg3 hnreg hmreg h6 h7 hzero3 h64_3 htone3 hB3 hD3 hMU3
    have hmemf' : MemExcept s3 sf (RectIterationMod lay i) := (MemExcept.of_memOnlyIn_range hmemf).mono (fun a h => by
      right; right; right
      have hh := Nat.mul_le_mul_right lay.bStride (show k ≤ k+1 by omega)
      simp only [InRange,RectLayout.btmpBase] at h ⊢; omega)
    have hbudget : 6*((k-i)*k) ≤ 6*k*k := by
      calc 6*((k-i)*k) ≤ 6*(k*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    refine ⟨sf,depDeleteRow B1 i,MU,D,i,true,(rpre.thenDo rf).mono ?_ ?_,hpcf,hregf,hmem3.trans hmemf',
      sameRowLat_trans hlatf hlat,hinvf,hrowsf,hgsf,h64f,htonef,hBf,hDf,hMUf,⟨rfl,?_,?_,?_,?_⟩,?_,?_⟩
    · unfold cyRectIteration; omega
    · unfold cyRectIteration; omega
    · simpa using depDelete_last_zero B1 (by omega : i < k+1) hzrow
    · exact sameRowLat_trans (cutRows_delete_full B1 (by omega) hzrow) hlat
    · intro t ht hn'
      have h := depDelete_gso B1 (by omega : i < k+1) hzrow (show t+1 < k+1 by omega)
      simp only [if_neg (show ¬t < i by omega)] at h
      exact h.trans (hgseq (t+1) (by omega))
    · intro t ht hn'; simp only [depDeleteRow,show i ≤ t ∧ t+1 < k+1 by omega,dite_true]
      exact hTail (t+1) (by omega) (by omega)
    · intro t; rw [compressedPrefix_delete_eq B1 (by omega : i < k+1) hzrow]; exact (compressedPrefix_congr hgseq t).le
    · intro t ht hz
      have hilt : i ≤ t := by
        by_contra hn
        have hh := dep_bD_pos (padRows B0) (m := t+1) (by omega) (fun r hr => inv.hpos r (by omega))
        omega
      exact sameRowLat_trans (cutRows_delete_prefix B1 (by omega) hilt ht hzrow) (hcut1 (t+1))
  · obtain ⟨c,hc,hw⟩ := hw
    have hh : lay.bAddr i c = lay.bBase+i*lay.bStride+8*c := by simp [RectLayout.bAddr,FP_L_B]; ring
    have hne : B1 ⟨i,by omega⟩ (⟨c,hc⟩ : Fin k).castSucc ≠ 0 := by
      intro hzero
      have he := (getS_single_zero_iff s2 (lay.bAddr i c)).1 ((hB2 i c (by omega) hc).trans hzero)
      rw [hh] at he
      exact hw he
    have hpos := rowSqQ_one_le_of_nonzero_coordinate B1 i (by omega) (⟨c,hc⟩ : Fin k).castSucc hne
    obtain ⟨sf,C,MU',D',j,rf,hpcf,hregf,hmemf,hlatf,hinvf,hrowsf,hgsf,h64f,htonef,hBf,hDf,hMUf,hcase,hpref,hdetle⟩ :=
      run_rect_nonzero_tail lay B1 MU D hi1 (by omega) hinv hrows2 hgs2 hmu hpad hpos hpc3 hx5 hreg3 h64_3 htone3 hB3 hD3 hMU3
    have hmemf' : MemExcept s3 sf (RectIterationMod lay i) := hmemf.mono (fun _ h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
    refine ⟨sf,C,MU',D',j,false,(rpre.thenDo rf).mono ?_ ?_,hpcf,hregf,hmem3.trans hmemf',
      sameRowLat_trans hlatf hlat,hinvf,hrowsf,hgsf,h64f,htonef,hBf,hDf,hMUf,?_,?_,?_⟩
    · unfold cyRectIteration; omega
    · unfold cyRectIteration; omega
    · refine ⟨?_,?_,?_,?_⟩
      · rcases hcase with ⟨_,hC⟩ | ⟨_,_,hC⟩
        · rw [hC,hbD1 n hn]
        · rw [hC,bD_rowSwap_adj_ne B1 hi1 (by omega) hn (by omega),hbD1 n hn]
      · intro t ht hnt
        rcases hcase with ⟨_,hC⟩ | ⟨_,_,hC⟩
        · rw [hC,hgseq t ht]
        · rw [hC,dep_swap_suffix_preserved B1 hi1 (by omega) ht,hgseq t ht]
      · intro t ht hnt
        rcases hcase with ⟨_,hC⟩ | ⟨_,_,hC⟩
        · rw [hC]; exact hTail t ht (by omega)
        · rw [hC]; change B1 (Equiv.swap (⟨i-1,by omega⟩ : Fin (k+1)) ⟨i,by omega⟩ ⟨t,ht⟩) = _; rw [Equiv.swap_apply_of_ne_of_ne (show (⟨t,ht⟩ : Fin (k+1)) ≠ ⟨i-1,by omega⟩ by intro h; have hh := congrArg Fin.val h; change t=i-1 at hh; omega) (show (⟨t,ht⟩ : Fin (k+1)) ≠ ⟨i,by omega⟩ by intro h; have hh := congrArg Fin.val h; change t=i at hh; omega)]
          exact hTail t ht (by omega)
      · rcases hcase with ⟨hj,hC⟩ | ⟨hj,hC,_⟩
        · exact Or.inl ⟨hj,by rw [hC,hphi]⟩
        · exact Or.inr ⟨hj,by rwa [hphi] at hC⟩
    · intro t; exact (hpref t).trans (compressedPrefix_congr hgseq t).le
    · intro t ht hz
      have hilt : i ≤ t := by
        by_contra hn
        have hh := dep_bD_pos (padRows B0) (m := t+1) (by omega) (fun r hr => inv.hpos r (by omega))
        omega
      simp only [Bool.false_eq_true,if_false]
      rcases hcase with ⟨_,hC⟩ | ⟨_,_,hC⟩
      · rw [hC,hbD1 (t+1) (by omega),hz]; exact ⟨hcut1 _,rfl⟩
      · rw [hC,bD_rowSwap_adj_ne B1 hi1 (by omega) (by omega) (by omega),hbD1 (t+1) (by omega),hz]
        exact ⟨sameRowLat_trans (cutRows_swap_adj_ne B1 hi1 (by omega) (show t+1 ≠ i by omega)) (hcut1 _),rfl⟩

#print axioms run_rect_iteration_before_delete
end HermiteSVP.Gen
